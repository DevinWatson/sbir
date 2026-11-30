// sbir_host_ref.cpp — Portable Host C++17 compilation of `sbir_gpu_core.h`
// Runs the exact same device kernel logic on CPU without needing HIP or CUDA SDKs.

#include <chrono>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>

#include "../kernels/sbir_gpu_core.h"

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "Usage: sbir_host_ref <file1.sbir> [file2.sbir ...]\n");
        return 2;
    }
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
        if (!ifs.read(reinterpret_cast<char*>(buf.data()), sz)) return 1;
        std::string jpath;
        for (const char* p = path; *p; ++p) {
            if (*p == '\\') jpath += '/';
            else jpath += *p;
        }
        auto t0 = std::chrono::steady_clock::now();
        sbir_gpu::StepVerdict fv = sbir_gpu::validate_sbir_buffer(buf.data(), buf.size());
        if (fv.status != sbir_gpu::VERDICT_ACCEPT) {
            auto t1 = std::chrono::steady_clock::now();
            double us = std::chrono::duration<double, std::micro>(t1 - t0).count();
            std::printf(
                "{\"backend\":\"HOST_CPP\",\"file\":\"%s\",\"bytes\":%zu,"
                "\"steps\":0,\"verdict\":%u,\"code\":%u,\"total_us\":%.1f}\n",
                jpath.c_str(), buf.size(), fv.status, fv.code, us
            );
            continue;
        }

        sbir_gpu::SectionInfo s_steps = sbir_gpu::get_sec(buf.data(), sbir_gpu::SEC_STEPS);
        uint32_t step_count = s_steps.count;
        uint32_t agg_status = sbir_gpu::VERDICT_ACCEPT;
        uint32_t first_code = sbir_gpu::CODE_OK;
        for (uint32_t i = 0; i < step_count; ++i) {
            sbir_gpu::StepVerdict v = sbir_gpu::check_step_device(buf.data(), i);
            if (v.status == sbir_gpu::VERDICT_REJECT) {
                agg_status = sbir_gpu::VERDICT_REJECT;
                first_code = v.code;
            } else if (v.status == sbir_gpu::VERDICT_INCONCLUSIVE && agg_status == sbir_gpu::VERDICT_ACCEPT) {
                agg_status = sbir_gpu::VERDICT_INCONCLUSIVE;
                first_code = v.code;
            }
        }
        auto t1 = std::chrono::steady_clock::now();
        double us = std::chrono::duration<double, std::micro>(t1 - t0).count();
        std::printf(
            "{\"backend\":\"HOST_CPP\",\"file\":\"%s\",\"bytes\":%zu,"
            "\"steps\":%u,\"verdict\":%u,\"code\":%u,\"total_us\":%.1f}\n",
            jpath.c_str(), buf.size(), step_count, agg_status, first_code, us
        );
    }
    return 0;
}
