// sbir_hip_batch_bench.cpp — Host benchmark runner for batched SBIR v1 verification on AMD HIP.
// Acquires shared Windows GPU slot semaphore BEFORE dynamically loading `amdhip64`,
// dispatches 10,000+ distinct certificates in a single packed GPU buffer (1 thread/cert),
// measures H2D, kernel, D2H, and end-to-end throughput, and performs full deterministic
// single-threaded CPU replay over all N certificates (asserting cpu_gpu_mismatches == 0).

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>

#include "../kernels/sbir_gpu_core.h"
#include "gpu_slot_win.h"

#ifndef _WIN32
#include <dlfcn.h>
#endif

using hipError_t = int;
using hipModule_t = void*;
using hipFunction_t = void*;
using hipDeviceptr_t = void*;
static constexpr hipError_t hipSuccess = 0;

struct HipApi {
    hipError_t (*hipInit)(unsigned int) = nullptr;
    hipError_t (*hipDeviceGetName)(char*, int, int) = nullptr;
    hipError_t (*hipModuleLoad)(hipModule_t*, const char*) = nullptr;
    hipError_t (*hipModuleUnload)(hipModule_t) = nullptr;
    hipError_t (*hipModuleGetFunction)(hipFunction_t*, hipModule_t, const char*) = nullptr;
    hipError_t (*hipMalloc)(void**, size_t) = nullptr;
    hipError_t (*hipFree)(void*) = nullptr;
    hipError_t (*hipMemset)(void*, int, size_t) = nullptr;
    hipError_t (*hipMemcpyHtoD)(hipDeviceptr_t, const void*, size_t) = nullptr;
    hipError_t (*hipMemcpyDtoH)(void*, hipDeviceptr_t, size_t) = nullptr;
    hipError_t (*hipModuleLaunchKernel)(
        hipFunction_t, unsigned int, unsigned int, unsigned int,
        unsigned int, unsigned int, unsigned int, unsigned int,
        void*, void**, void**
    ) = nullptr;
    hipError_t (*hipDeviceSynchronize)() = nullptr;
    const char* (*hipGetErrorString)(hipError_t) = nullptr;

    bool load() {
#ifdef _WIN32
        const char* candidates[] = {
            "C:\\Program Files\\AMD\\ROCm\\6.4\\bin\\amdhip64_6.dll",
            "amdhip64_6.dll",
            "amdhip64.dll"
        };
        HMODULE mod = nullptr;
        for (const char* c : candidates) {
            mod = LoadLibraryA(c);
            if (mod) break;
        }
        if (!mod) {
            std::fprintf(stderr, "Failed to load amdhip64 DLL\n");
            return false;
        }
        auto sym = [&](const char* name) -> void* {
            return reinterpret_cast<void*>(GetProcAddress(mod, name));
        };
#else
        void* mod = dlopen("libamdhip64.so", RTLD_LAZY);
        if (!mod) return false;
        auto sym = [&](const char* name) -> void* { return dlsym(mod, name); };
#endif
        hipInit = reinterpret_cast<decltype(hipInit)>(sym("hipInit"));
        hipDeviceGetName = reinterpret_cast<decltype(hipDeviceGetName)>(sym("hipDeviceGetName"));
        hipModuleLoad = reinterpret_cast<decltype(hipModuleLoad)>(sym("hipModuleLoad"));
        hipModuleUnload = reinterpret_cast<decltype(hipModuleUnload)>(sym("hipModuleUnload"));
        hipModuleGetFunction = reinterpret_cast<decltype(hipModuleGetFunction)>(sym("hipModuleGetFunction"));
        hipMalloc = reinterpret_cast<decltype(hipMalloc)>(sym("hipMalloc"));
        hipFree = reinterpret_cast<decltype(hipFree)>(sym("hipFree"));
        hipMemset = reinterpret_cast<decltype(hipMemset)>(sym("hipMemset"));
        hipMemcpyHtoD = reinterpret_cast<decltype(hipMemcpyHtoD)>(sym("hipMemcpyHtoD"));
        hipMemcpyDtoH = reinterpret_cast<decltype(hipMemcpyDtoH)>(sym("hipMemcpyDtoH"));
        hipModuleLaunchKernel = reinterpret_cast<decltype(hipModuleLaunchKernel)>(sym("hipModuleLaunchKernel"));
        hipDeviceSynchronize = reinterpret_cast<decltype(hipDeviceSynchronize)>(sym("hipDeviceSynchronize"));
        hipGetErrorString = reinterpret_cast<decltype(hipGetErrorString)>(sym("hipGetErrorString"));
        return hipInit && hipDeviceGetName && hipModuleLoad && hipModuleUnload &&
               hipModuleGetFunction && hipMalloc && hipFree && hipMemset &&
               hipMemcpyHtoD && hipMemcpyDtoH && hipModuleLaunchKernel &&
               hipDeviceSynchronize && hipGetErrorString;
    }
};

#define HIP_CALL(api, expr)                                                                      \
    do {                                                                                         \
        hipError_t _e = (expr);                                                                  \
        if (_e != hipSuccess) {                                                                  \
            std::fprintf(stderr, "HIP error %d (%s) at line %d\n", _e,                           \
                         (api).hipGetErrorString(_e), __LINE__);                                 \
            return 1;                                                                            \
        }                                                                                        \
    } while (0)

static sbir_gpu::StepVerdict verify_cert_cpu(const uint8_t* buf, size_t len) {
    sbir_gpu::StepVerdict fv = sbir_gpu::validate_sbir_buffer(buf, len);
    if (fv.status != sbir_gpu::VERDICT_ACCEPT) {
        return fv;
    }
    sbir_gpu::SectionInfo s_steps = sbir_gpu::get_sec(buf, sbir_gpu::SEC_STEPS);
    uint32_t step_count = s_steps.count;
    uint32_t agg_status = sbir_gpu::VERDICT_ACCEPT;
    uint32_t first_code = sbir_gpu::CODE_OK;
    for (uint32_t i = 0; i < step_count; ++i) {
        sbir_gpu::StepVerdict v = sbir_gpu::check_step_device(buf, i);
        if (v.status == sbir_gpu::VERDICT_REJECT) {
            agg_status = sbir_gpu::VERDICT_REJECT;
            first_code = v.code;
        } else if (v.status == sbir_gpu::VERDICT_INCONCLUSIVE && agg_status == sbir_gpu::VERDICT_ACCEPT) {
            agg_status = sbir_gpu::VERDICT_INCONCLUSIVE;
            first_code = v.code;
        }
    }
    return {agg_status, first_code};
}

int main(int argc, char** argv) {
    if (argc < 3) {
        std::fprintf(stderr, "Usage: sbir_hip_batch_bench <kernel.hsaco> <batch.sbirpack> [out.json]\n");
        return 2;
    }
    const char* hsaco_path = argv[1];
    const char* pack_path = argv[2];
    const char* out_json_path = (argc >= 4) ? argv[3] : nullptr;

    std::ifstream ifs(pack_path, std::ios::binary | std::ios::ate);
    if (!ifs) {
        std::fprintf(stderr, "Cannot open pack file %s\n", pack_path);
        return 1;
    }
    std::streamsize pack_sz = ifs.tellg();
    ifs.seekg(0, std::ios::beg);
    if (pack_sz < 16) {
        std::fprintf(stderr, "Pack file too small\n");
        return 1;
    }
    std::vector<uint8_t> raw(static_cast<size_t>(pack_sz));
    if (!ifs.read(reinterpret_cast<char*>(raw.data()), pack_sz)) return 1;

    if (std::memcmp(raw.data(), "SBIRPACK", 8) != 0) {
        std::fprintf(stderr, "Invalid SBIRPACK magic\n");
        return 1;
    }
    uint32_t num_certs = sbir_gpu::rd_u32(raw.data(), 8);
    uint64_t data_start = 16ULL + static_cast<uint64_t>(num_certs) * 16ULL;
    if (num_certs == 0 || data_start > raw.size()) {
        std::fprintf(stderr, "Invalid SBIRPACK index\n");
        return 1;
    }

    std::vector<uint64_t> offsets(num_certs);
    std::vector<uint32_t> lengths(num_certs);
    for (uint32_t i = 0; i < num_certs; ++i) {
        uint32_t idx_off = 16u + i * 16u;
        uint64_t file_off = sbir_gpu::rd_u64(raw.data(), idx_off);
        uint32_t len = sbir_gpu::rd_u32(raw.data(), idx_off + 8u);
        if (file_off < data_start || file_off + len > raw.size()) {
            std::fprintf(stderr, "Corrupt pack entry %u\n", i);
            return 1;
        }
        offsets[i] = file_off - data_start;
        lengths[i] = len;
    }
    const uint8_t* certs_buf = raw.data() + data_start;
    size_t total_bytes = raw.size() - static_cast<size_t>(data_start);

    // 1. Acquire GPU slot BEFORE loading amdhip64 (strict AGENTS.md compliance)
    GpuSlotLease lease;
    if (!lease.acquire()) {
        std::fprintf(stderr, "Failed to acquire GPU slot lease.\n");
        return 1;
    }

    HipApi hip;
    if (!hip.load()) return 1;
    HIP_CALL(hip, hip.hipInit(0));

    char dev_name[256] = {0};
    HIP_CALL(hip, hip.hipDeviceGetName(dev_name, sizeof(dev_name), 0));

    hipModule_t module = nullptr;
    hipFunction_t fn = nullptr;
    HIP_CALL(hip, hip.hipModuleLoad(&module, hsaco_path));
    HIP_CALL(hip, hip.hipModuleGetFunction(&fn, module, "k_verify_sbir_batch"));

    void* d_certs = nullptr;
    void* d_offsets = nullptr;
    void* d_lengths = nullptr;
    void* d_verdicts = nullptr;

    HIP_CALL(hip, hip.hipMalloc(&d_certs, total_bytes));
    HIP_CALL(hip, hip.hipMalloc(&d_offsets, num_certs * sizeof(uint64_t)));
    HIP_CALL(hip, hip.hipMalloc(&d_lengths, num_certs * sizeof(uint32_t)));
    HIP_CALL(hip, hip.hipMalloc(&d_verdicts, num_certs * sizeof(sbir_gpu::StepVerdict)));

    auto th0 = std::chrono::steady_clock::now();
    HIP_CALL(hip, hip.hipMemcpyHtoD(d_certs, certs_buf, total_bytes));
    HIP_CALL(hip, hip.hipMemcpyHtoD(d_offsets, offsets.data(), num_certs * sizeof(uint64_t)));
    HIP_CALL(hip, hip.hipMemcpyHtoD(d_lengths, lengths.data(), num_certs * sizeof(uint32_t)));
    HIP_CALL(hip, hip.hipMemset(d_verdicts, 0, num_certs * sizeof(sbir_gpu::StepVerdict)));
    auto th1 = std::chrono::steady_clock::now();

    uint32_t block_dim_x = 64;
    uint32_t grid_dim_x = (num_certs + block_dim_x - 1) / block_dim_x;
    void* args[] = { &d_certs, &d_offsets, &d_lengths, &num_certs, &block_dim_x, &d_verdicts };

    auto tk0 = std::chrono::steady_clock::now();
    HIP_CALL(hip, hip.hipModuleLaunchKernel(
        fn, grid_dim_x, 1, 1, block_dim_x, 1, 1, 0, nullptr, args, nullptr));
    HIP_CALL(hip, hip.hipDeviceSynchronize());
    auto tk1 = std::chrono::steady_clock::now();

    std::vector<sbir_gpu::StepVerdict> gpu_verdicts(num_certs);
    auto td0 = std::chrono::steady_clock::now();
    HIP_CALL(hip, hip.hipMemcpyDtoH(gpu_verdicts.data(), d_verdicts,
                                    num_certs * sizeof(sbir_gpu::StepVerdict)));
    auto td1 = std::chrono::steady_clock::now();

    HIP_CALL(hip, hip.hipFree(d_certs));
    HIP_CALL(hip, hip.hipFree(d_offsets));
    HIP_CALL(hip, hip.hipFree(d_lengths));
    HIP_CALL(hip, hip.hipFree(d_verdicts));
    HIP_CALL(hip, hip.hipModuleUnload(module));

    double h2d_ms = std::chrono::duration<double, std::milli>(th1 - th0).count();
    double kernel_ms = std::chrono::duration<double, std::milli>(tk1 - tk0).count();
    double d2h_ms = std::chrono::duration<double, std::milli>(td1 - td0).count();
    double gpu_end_to_end_ms = h2d_ms + kernel_ms + d2h_ms;
    double gpu_certs_per_sec = static_cast<double>(num_certs) / (gpu_end_to_end_ms / 1000.0);

    // 2. Full deterministic single-threaded CPU replay over all N certificates (Consumer GPU SDC guard)
    uint32_t accept_count = 0;
    uint32_t reject_count = 0;
    uint32_t inconclusive_count = 0;
    uint32_t mismatches = 0;

    auto tc0 = std::chrono::steady_clock::now();
    for (uint32_t i = 0; i < num_certs; ++i) {
        sbir_gpu::StepVerdict cv = verify_cert_cpu(certs_buf + offsets[i], lengths[i]);
        if (cv.status == sbir_gpu::VERDICT_ACCEPT) accept_count++;
        else if (cv.status == sbir_gpu::VERDICT_REJECT) reject_count++;
        else inconclusive_count++;

        if (cv.status != gpu_verdicts[i].status || cv.code != gpu_verdicts[i].code) {
            if (mismatches < 10) {
                std::fprintf(stderr, "MISMATCH cert %u: cpu=(%u,%u) gpu=(%u,%u)\n",
                             i, cv.status, cv.code, gpu_verdicts[i].status, gpu_verdicts[i].code);
            }
            mismatches++;
        }
    }
    auto tc1 = std::chrono::steady_clock::now();
    double cpu_ms = std::chrono::duration<double, std::milli>(tc1 - tc0).count();
    double cpu_certs_per_sec = static_cast<double>(num_certs) / (cpu_ms / 1000.0);
    double speedup = cpu_ms / gpu_end_to_end_ms;

    char json_buf[2048];
    std::snprintf(
        json_buf, sizeof(json_buf),
        "{\n"
        "  \"backend\": \"AMD_HIP\",\n"
        "  \"device\": \"%s\",\n"
        "  \"num_certs\": %u,\n"
        "  \"total_bytes\": %zu,\n"
        "  \"accept_count\": %u,\n"
        "  \"reject_count\": %u,\n"
        "  \"inconclusive_count\": %u,\n"
        "  \"h2d_ms\": %.3f,\n"
        "  \"kernel_ms\": %.3f,\n"
        "  \"d2h_ms\": %.3f,\n"
        "  \"gpu_end_to_end_ms\": %.3f,\n"
        "  \"gpu_certs_per_sec\": %.1f,\n"
        "  \"cpu_replay_single_thread_ms\": %.3f,\n"
        "  \"cpu_certs_per_sec\": %.1f,\n"
        "  \"speedup_gpu_vs_cpu_1t\": %.2f,\n"
        "  \"cpu_gpu_mismatches\": %u\n"
        "}\n",
        dev_name, num_certs, total_bytes,
        accept_count, reject_count, inconclusive_count,
        h2d_ms, kernel_ms, d2h_ms, gpu_end_to_end_ms, gpu_certs_per_sec,
        cpu_ms, cpu_certs_per_sec, speedup, mismatches
    );

    std::printf("%s", json_buf);
    if (out_json_path != nullptr) {
        std::ofstream ofs(out_json_path, std::ios::binary);
        if (ofs) {
            ofs << json_buf;
        }
    }

    if (mismatches != 0) {
        std::fprintf(stderr, "FATAL: %u CPU/GPU mismatches detected!\n", mismatches);
        return 1;
    }
    return 0;
}
