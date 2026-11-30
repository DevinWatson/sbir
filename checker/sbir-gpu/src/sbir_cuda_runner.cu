// sbir_cuda_runner.cu — NVIDIA CUDA lockstep verifier for flat `.sbir` v1 buffers.
// Compiles cleanly with `nvcc -O3 -std=c++17 sbir_cuda_runner.cu -o sbir_cuda_runner`.
// Shares the exact same `sbir_gpu_core.h` device kernel as AMD HIP and Host C++.

#include <cuda_runtime.h>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>

#include "../kernels/sbir_gpu_core.h"

#define CUDA_CHECK(call)                                                                            \
    do {                                                                                            \
        cudaError_t _e = (call);                                                                    \
        if (_e != cudaSuccess) {                                                                    \
            std::fprintf(stderr, "CUDA error %d (%s) at %s:%d\n", int(_e), cudaGetErrorString(_e),  \
                         __FILE__, __LINE__);                                                       \
            return 1;                                                                               \
        }                                                                                           \
    } while (0)

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "Usage: sbir_cuda_runner <file1.sbir> [file2.sbir ...]\n");
        return 2;
    }

    cudaDeviceProp prop{};
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));

    int overall_rc = 0;
    for (int argi = 1; argi < argc; ++argi) {
        const char* path = argv[argi];
        std::ifstream ifs(path, std::ios::binary | std::ios::ate);
        if (!ifs) {
            std::fprintf(stderr, "Cannot open %s\n", path);
            return 1;
        }
        std::streamsize sz = ifs.tellg();
        ifs.seekg(0, std::ios::beg);
        std::vector<uint8_t> buf(static_cast<size_t>(sz));
        if (!ifs.read(reinterpret_cast<char*>(buf.data()), sz)) {
            std::fprintf(stderr, "Failed reading %s\n", path);
            return 1;
        }
        if (buf.size() < 832 || std::memcmp(buf.data(), "SBIR\0\0v1", 8) != 0) {
            std::fprintf(stderr, "Invalid SBIR header in %s\n", path);
            return 1;
        }

        // Validate the whole buffer on the host before anything reaches the
        // device (header, sections, Merkle root, every record). An invalid
        // buffer is reported here and never uploaded.
        {
            sbir_gpu::StepVerdict fv = sbir_gpu::validate_sbir_buffer(buf.data(), buf.size());
            if (fv.status != sbir_gpu::VERDICT_ACCEPT) {
                std::printf(
                    "{\"backend\":\"CUDA\",\"file\":\"%s\",\"bytes\":%zu,\"steps\":0,"
                    "\"verdict\":%u,\"code\":%u,\"cpu_gpu_mismatches\":0,\"validated_on_host\":true}\n",
                    path, buf.size(), fv.status, fv.code);
                continue;
            }
        }

        sbir_gpu::SectionInfo s_steps = sbir_gpu::get_sec(buf.data(), sbir_gpu::SEC_STEPS);
        uint32_t step_count = s_steps.count;
        uint32_t max_level = 0;
        for (uint32_t i = 0; i < step_count; ++i) {
            uint32_t lv = sbir_gpu::rd_u32(buf.data(), s_steps.offset + i * 48 + 4);
            if (lv > max_level) max_level = lv;
        }

        auto t0 = std::chrono::steady_clock::now();
        uint8_t* d_buf = nullptr;
        sbir_gpu::StepVerdict* d_verd = nullptr;
        CUDA_CHECK(cudaMalloc(reinterpret_cast<void**>(&d_buf), buf.size()));
        if (step_count > 0) {
            CUDA_CHECK(cudaMalloc(reinterpret_cast<void**>(&d_verd),
                                  step_count * sizeof(sbir_gpu::StepVerdict)));
            CUDA_CHECK(cudaMemset(d_verd, 0, step_count * sizeof(sbir_gpu::StepVerdict)));
        }
        CUDA_CHECK(cudaMemcpy(d_buf, buf.data(), buf.size(), cudaMemcpyHostToDevice));

        auto tk0 = std::chrono::steady_clock::now();
        if (step_count > 0) {
            uint32_t threads = 64;
            uint32_t blocks = (step_count + threads - 1) / threads;
            for (uint32_t lv = 0; lv <= max_level; ++lv) {
                sbir_gpu::k_check_sbir_stratum<<<blocks, threads>>>(
                    d_buf, step_count, lv, d_verd
                );
                CUDA_CHECK(cudaGetLastError());
                CUDA_CHECK(cudaDeviceSynchronize());
            }
        }
        auto tk1 = std::chrono::steady_clock::now();

        std::vector<sbir_gpu::StepVerdict> gpu_verd(step_count);
        if (step_count > 0) {
            CUDA_CHECK(cudaMemcpy(gpu_verd.data(), d_verd,
                                  step_count * sizeof(sbir_gpu::StepVerdict),
                                  cudaMemcpyDeviceToHost));
        }
        auto t1 = std::chrono::steady_clock::now();

        CUDA_CHECK(cudaFree(d_buf));
        if (d_verd) CUDA_CHECK(cudaFree(d_verd));

        uint32_t mismatches = 0;
        uint32_t agg_status = sbir_gpu::VERDICT_ACCEPT;
        uint32_t first_code = sbir_gpu::CODE_OK;
        for (uint32_t i = 0; i < step_count; ++i) {
            sbir_gpu::StepVerdict cpu_v = sbir_gpu::check_step_device(buf.data(), i);
            if (cpu_v.status != gpu_verd[i].status || cpu_v.code != gpu_verd[i].code) {
                mismatches++;
            }
            if (gpu_verd[i].status == sbir_gpu::VERDICT_REJECT) {
                agg_status = sbir_gpu::VERDICT_REJECT;
                first_code = gpu_verd[i].code;
            } else if (gpu_verd[i].status == sbir_gpu::VERDICT_INCONCLUSIVE && agg_status == sbir_gpu::VERDICT_ACCEPT) {
                agg_status = sbir_gpu::VERDICT_INCONCLUSIVE;
                first_code = gpu_verd[i].code;
            }
        }

        double total_us = std::chrono::duration<double, std::micro>(t1 - t0).count();
        double kernel_us = std::chrono::duration<double, std::micro>(tk1 - tk0).count();
        std::string jpath;
        for (const char* p = path; *p; ++p) {
            if (*p == '\\') jpath += '/';
            else jpath += *p;
        }
        std::printf(
            "{\"backend\":\"CUDA\",\"device\":\"%s\",\"file\":\"%s\",\"bytes\":%zu,"
            "\"steps\":%u,\"strata\":%u,\"verdict\":%u,\"code\":%u,\"cpu_gpu_mismatches\":%u,"
            "\"kernel_us\":%.1f,\"total_us\":%.1f}\n",
            prop.name, jpath.c_str(), buf.size(), step_count, (step_count ? max_level + 1 : 0),
            agg_status, first_code, mismatches, kernel_us, total_us
        );
        if (mismatches != 0) {
            std::fprintf(stderr, "FATAL: CPU/GPU mismatch detected on %s!\n", path);
            overall_rc = 1;
        }
    }
    return overall_rc;
}
