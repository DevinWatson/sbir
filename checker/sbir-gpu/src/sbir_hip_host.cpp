// sbir_hip_host.cpp — Host launcher for AMD ROCm HIP `sbir_gfx1100.hsaco` code object.
// Acquires shared Windows GPU slot semaphore BEFORE dynamically loading `amdhip64`,
// loads the standalone `.hsaco` binary, runs lockstep stratum verification on GPU,
// and compares every step bit-for-bit against host-compiled `sbir_gpu_core.h`.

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

static std::string json_escape(const char* s) {
    std::string out;
    if (!s) return out;
    for (const unsigned char* p = reinterpret_cast<const unsigned char*>(s); *p; ++p) {
        unsigned char c = *p;
        if (c == '"') out += "\\\"";
        else if (c == '\\') out += "\\\\";
        else if (c == '\b') out += "\\b";
        else if (c == '\f') out += "\\f";
        else if (c == '\n') out += "\\n";
        else if (c == '\r') out += "\\r";
        else if (c == '\t') out += "\\t";
        else if (c < 0x20u) {
            char buf[8];
            std::snprintf(buf, sizeof(buf), "\\u%04x", static_cast<unsigned>(c));
            out += buf;
        } else {
            out += static_cast<char>(c);
        }
    }
    return out;
}

int main(int argc, char** argv) {
    if (argc < 3) {
        std::fprintf(stderr, "Usage: sbir_hip_host <kernel.hsaco> <file1.sbir> [file2.sbir ...]\n");
        return 2;
    }
    const char* hsaco_path = argv[1];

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
    HIP_CALL(hip, hip.hipModuleGetFunction(&fn, module, "k_check_sbir_stratum_c"));

    int overall_rc = 0;
    for (int argi = 2; argi < argc; ++argi) {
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
        if (buf.size() < 832 || std::memcmp(buf.data(), "SBIR\0\0v1", 8) != 0) {
            std::fprintf(stderr, "Invalid SBIR header in %s\n", path);
            return 1;
        }

        // Validate the whole buffer on the host before anything reaches the
        // device: header, sections, Merkle root and every record. An invalid
        // buffer is reported here and never uploaded, so the kernel cannot read
        // out of bounds.
        {
            sbir_gpu::StepVerdict fv = sbir_gpu::validate_sbir_buffer(buf.data(), buf.size());
            if (fv.status != sbir_gpu::VERDICT_ACCEPT) {
                std::string jpath = json_escape(path);
                std::printf(
                    "{\"backend\":\"HIP\",\"file\":\"%s\",\"bytes\":%zu,\"steps\":0,"
                    "\"verdict\":%u,\"code\":%u,\"cpu_gpu_mismatches\":0,\"validated_on_host\":true}\n",
                    jpath.c_str(), buf.size(), fv.status, fv.code);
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
        void* d_buf = nullptr;
        void* d_verd = nullptr;
        HIP_CALL(hip, hip.hipMalloc(&d_buf, buf.size()));
        if (step_count > 0) {
            HIP_CALL(hip, hip.hipMalloc(&d_verd, step_count * sizeof(sbir_gpu::StepVerdict)));
            HIP_CALL(hip, hip.hipMemset(d_verd, 0, step_count * sizeof(sbir_gpu::StepVerdict)));
        }
        HIP_CALL(hip, hip.hipMemcpyHtoD(d_buf, buf.data(), buf.size()));

        auto tk0 = std::chrono::steady_clock::now();
        if (step_count > 0) {
            uint32_t block_dim_x = 64;
            uint32_t grid_dim_x = (step_count + block_dim_x - 1) / block_dim_x;
            for (uint64_t lv64 = 0; lv64 <= static_cast<uint64_t>(max_level); ++lv64) {
                uint32_t lv = static_cast<uint32_t>(lv64);
                void* args[] = { &d_buf, &step_count, &lv, &block_dim_x, &d_verd };
                HIP_CALL(hip, hip.hipModuleLaunchKernel(
                    fn, grid_dim_x, 1, 1, block_dim_x, 1, 1, 0, nullptr, args, nullptr));
                HIP_CALL(hip, hip.hipDeviceSynchronize());
            }
        }
        auto tk1 = std::chrono::steady_clock::now();

        std::vector<sbir_gpu::StepVerdict> gpu_verd(step_count);
        if (step_count > 0) {
            HIP_CALL(hip, hip.hipMemcpyDtoH(gpu_verd.data(), d_verd,
                                            step_count * sizeof(sbir_gpu::StepVerdict)));
        }
        auto t1 = std::chrono::steady_clock::now();

        HIP_CALL(hip, hip.hipFree(d_buf));
        if (d_verd) HIP_CALL(hip, hip.hipFree(d_verd));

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
        std::string jpath = json_escape(path);
        std::printf(
            "{\"backend\":\"HIP\",\"device\":\"%s\",\"file\":\"%s\",\"bytes\":%zu,"
            "\"steps\":%u,\"strata\":%llu,\"verdict\":%u,\"code\":%u,\"cpu_gpu_mismatches\":%u,"
            "\"kernel_us\":%.1f,\"total_us\":%.1f}\n",
            dev_name, jpath.c_str(), buf.size(), step_count,
            (step_count ? static_cast<unsigned long long>(max_level) + 1ULL : 0ULL),
            agg_status, first_code, mismatches, kernel_us, total_us
        );
        if (mismatches != 0) {
            std::fprintf(stderr, "FATAL: CPU/GPU mismatch on %s\n", path);
            overall_rc = 1;
        }
    }

    HIP_CALL(hip, hip.hipModuleUnload(module));
    return overall_rc;
}
