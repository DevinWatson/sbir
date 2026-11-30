// sbir_spine_hip_host.cpp — Host runner for SBIR Proof-Spine Optimizer on AMD HIP
// Acquires Global\CodexThetaDisplayGPU-slots-v1 BEFORE loading amdhip64.
// Dispatches:
//   1) sbir_pareto_inline_kernel (65,536 trajs x 64 steps = 4,194,304 Pareto evals)
//   2) sbir_clone_mine_kernel    (262,144 SpineExpr nodes, bottom-up depth 3..8 clones)
// Performs 100% deterministic CPU replay of all 65,536 Pareto masks, full step-by-step
// replay of winning + 256 trajectories, and all 262,144 subtree hashes + clone buckets,
// asserting cpu_gpu_mismatches == 0.

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <unordered_map>
#include <vector>

#include "../kernels/sbir_spine_abi.h"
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

static sbir_spine::ParetoResult replay_pareto_traj_cpu(
    const sbir_spine::SpineDeclNode* decls,
    const sbir_spine::SpineEdge* edges,
    uint32_t num_decls,
    uint32_t tid,
    uint32_t num_steps,
    uint64_t seed
) {
    uint32_t n = (num_decls <= sbir_spine::MAX_PARETO_DECLS) ? num_decls : sbir_spine::MAX_PARETO_DECLS;
    uint64_t rng = seed ^ (static_cast<uint64_t>(tid) * 0x9E3779B97F4A7C15ULL);
    (void)sbir_spine::splitmix64(rng);

    uint64_t cur_mask[4] = {0ULL, 0ULL, 0ULL, 0ULL};
    if ((tid & 1u) != 0u && n > 0u) {
        for (uint32_t k = 0; k < 8u; ++k) {
            uint32_t c = sbir_spine::fast_range_u32(static_cast<uint32_t>(sbir_spine::splitmix64(rng)), n);
            if ((decls[c].flags & sbir_spine::DECL_FLAG_HOT_CANDIDATE) != 0u &&
                (decls[c].flags & sbir_spine::DECL_FLAG_ROOT_PINNED) == 0u) {
                sbir_spine::mask_flip(cur_mask, c);
            }
        }
    }

    int64_t cur_expr = 0, cur_byte = 0;
    uint32_t cur_inl = 0, cur_casc = 0;
    sbir_spine::eval_inline_mask(decls, edges, n, cur_mask, cur_expr, cur_byte, cur_inl, cur_casc);

    sbir_spine::ParetoResult best{};
    for (int i = 0; i < 4; ++i) best.mask[i] = cur_mask[i];
    best.net_expr_save = cur_expr;
    best.net_byte_save = cur_byte;
    best.inlined_count = cur_inl;
    best.cascade_count = cur_casc;
    best.traj_id = tid;
    best.step_id = 0u;

    for (uint32_t step = 1u; step <= num_steps; ++step) {
        uint32_t c = sbir_spine::fast_range_u32(static_cast<uint32_t>(sbir_spine::splitmix64(rng)), n);
        if ((decls[c].flags & sbir_spine::DECL_FLAG_HOT_CANDIDATE) == 0u ||
            (decls[c].flags & sbir_spine::DECL_FLAG_ROOT_PINNED) != 0u) {
            continue;
        }

        uint64_t trial_mask[4] = {cur_mask[0], cur_mask[1], cur_mask[2], cur_mask[3]};
        sbir_spine::mask_flip(trial_mask, c);

        int64_t t_expr = 0, t_byte = 0;
        uint32_t t_inl = 0, t_casc = 0;
        sbir_spine::eval_inline_mask(decls, edges, n, trial_mask, t_expr, t_byte, t_inl, t_casc);

        if (t_expr > best.net_expr_save ||
            (t_expr == best.net_expr_save && t_byte > best.net_byte_save)) {
            for (int i = 0; i < 4; ++i) best.mask[i] = trial_mask[i];
            best.net_expr_save = t_expr;
            best.net_byte_save = t_byte;
            best.inlined_count = t_inl;
            best.cascade_count = t_casc;
            best.step_id = step;
        }

        if (t_expr >= cur_expr || (sbir_spine::splitmix64(rng) & 15ULL) == 0ULL) {
            for (int i = 0; i < 4; ++i) cur_mask[i] = trial_mask[i];
            cur_expr = t_expr;
            cur_byte = t_byte;
            cur_inl = t_inl;
            cur_casc = t_casc;
        }
    }
    return best;
}

static void generate_synthetic_slop_dag(
    uint64_t seed,
    uint32_t num_decls,
    uint32_t num_exprs,
    std::vector<sbir_spine::SpineDeclNode>& decls,
    std::vector<sbir_spine::SpineEdge>& edges,
    std::vector<sbir_spine::SpineExpr>& exprs
) {
    uint64_t rng = seed ^ 0xD1B54A32D192ED03ULL;
    decls.resize(num_decls);
    edges.clear();

    // 1. Build 256-decl call graph with realistic AI-slop profiles & cascade chains
    for (uint32_t i = 0; i < num_decls; ++i) {
        sbir_spine::SpineDeclNode& d = decls[i];
        d.decl_id = i;
        d.edge_offset = static_cast<uint32_t>(edges.size());
        d.edge_count = 0u;

        if (i < 16u) {
            // Pinned root theorems
            d.flags = sbir_spine::DECL_FLAG_ROOT_PINNED;
            d.expr_count = 80u + (static_cast<uint32_t>(sbir_spine::splitmix64(rng)) & 63u);
            d.byte_size = d.expr_count * 16u;
            d.ref_count = 0u;
            d.inline_cost = 0u;
        } else if (i < 96u) {
            // Tiny/wrapper hot candidates (profitable to inline)
            d.flags = sbir_spine::DECL_FLAG_HOT_CANDIDATE;
            d.expr_count = 4u + (static_cast<uint32_t>(sbir_spine::splitmix64(rng)) & 7u);
            d.byte_size = d.expr_count * 16u;
            d.ref_count = 1u + (static_cast<uint32_t>(sbir_spine::splitmix64(rng)) & 3u);
            d.inline_cost = 6u + (static_cast<uint32_t>(sbir_spine::splitmix64(rng)) & 5u);
        } else if (i < 176u) {
            // Medium lemmas (borderline, profitable when cascade-coupled)
            d.flags = sbir_spine::DECL_FLAG_HOT_CANDIDATE;
            d.expr_count = 12u + (static_cast<uint32_t>(sbir_spine::splitmix64(rng)) & 15u);
            d.byte_size = d.expr_count * 16u;
            d.ref_count = 2u + (static_cast<uint32_t>(sbir_spine::splitmix64(rng)) & 3u);
            d.inline_cost = 8u + (static_cast<uint32_t>(sbir_spine::splitmix64(rng)) & 7u);
        } else {
            // Heavy shared theorems + single-use cascade targets
            bool is_cascade_leaf = (i >= 216u);
            d.flags = sbir_spine::DECL_FLAG_HOT_CANDIDATE;
            if (is_cascade_leaf) {
                d.expr_count = 18u + (static_cast<uint32_t>(sbir_spine::splitmix64(rng)) & 15u);
                d.ref_count = 1u; // single-use target waiting for caller inline cascade!
                d.inline_cost = 4u;
            } else {
                d.expr_count = 48u + (static_cast<uint32_t>(sbir_spine::splitmix64(rng)) & 63u);
                d.ref_count = 4u + (static_cast<uint32_t>(sbir_spine::splitmix64(rng)) & 7u);
                d.inline_cost = 4u + (static_cast<uint32_t>(sbir_spine::splitmix64(rng)) & 3u);
            }
            d.byte_size = d.expr_count * 16u;
        }

        // Add 2..4 outgoing edges to higher-indexed callees
        if (i + 1u < num_decls) {
            uint32_t out_deg = (i < 176u) ? (2u + (static_cast<uint32_t>(sbir_spine::splitmix64(rng)) & 1u)) : 1u;
            for (uint32_t e = 0; e < out_deg; ++e) {
                uint32_t span = num_decls - (i + 1u);
                uint32_t callee = (i + 1u) + sbir_spine::fast_range_u32(
                    static_cast<uint32_t>(sbir_spine::splitmix64(rng)), span);
                if (i < 96u && (e == 0u) && (216u + (i & 31u) < num_decls)) {
                    callee = 216u + (i & 31u);
                }
                edges.push_back({callee, 1u});
                d.edge_count++;
            }
        }
    }

    // 2. Build 262,144 SpineExpr nodes with injected cross-declaration depth-3..8 clones
    exprs.resize(num_exprs);
    uint32_t per_decl = num_exprs / num_decls;

    for (uint32_t d = 0; d < num_decls; ++d) {
        uint32_t base = d * per_decl;
        uint32_t end = (d + 1u == num_decls) ? num_exprs : (base + per_decl);

        for (uint32_t idx = base; idx < end; ++idx) {
            uint32_t local = idx - base;
            sbir_spine::SpineExpr& node = exprs[idx];

            // Inject deterministic cross-decl clone gadgets every 64 nodes
            // (a depth-4 binary subtree template shared across all declarations)
            uint32_t mod = local & 63u;
            uint32_t template_id = (local >> 6) & 15u; // 16 distinct cross-decl clone families
            if (mod >= 40u && mod <= 46u && local >= 7u) {
                // Depth-3..4 cloned subtree: nodes [40..46] form a shared 7-node binary tree
                uint32_t kind = ((mod & 1u) == 0u) ? 5u : 6u;
                node.kind_flags = (d << 16) | (2u << 8) | kind;
                node.payload = 0xCAFE0000u | (template_id << 4) | (mod - 40u);
                if (mod <= 43u) {
                    node.lhs = sbir_spine::NONE_U32;
                    node.rhs = sbir_spine::NONE_U32;
                } else if (mod == 44u) {
                    node.lhs = idx - 4u; // 40
                    node.rhs = idx - 3u; // 41
                } else if (mod == 45u) {
                    node.lhs = idx - 3u; // 42
                    node.rhs = idx - 2u; // 43
                } else { // mod == 46: depth 3 root of clone
                    node.lhs = idx - 2u; // 44
                    node.rhs = idx - 1u; // 45
                }
                continue;
            }

            uint32_t kind = 1u + (static_cast<uint32_t>(sbir_spine::splitmix64(rng)) & 7u);
            node.kind_flags = (d << 16) | kind;
            node.payload = static_cast<uint32_t>(sbir_spine::splitmix64(rng));

            if (local < 4u || (kind <= 2u)) {
                node.lhs = sbir_spine::NONE_U32;
                node.rhs = sbir_spine::NONE_U32;
            } else {
                uint32_t off1 = 1u + sbir_spine::fast_range_u32(
                    static_cast<uint32_t>(sbir_spine::splitmix64(rng)), (local < 16u) ? local : 16u);
                uint32_t off2 = 1u + sbir_spine::fast_range_u32(
                    static_cast<uint32_t>(sbir_spine::splitmix64(rng)), (local < 16u) ? local : 16u);
                node.lhs = idx - off1;
                node.rhs = (kind >= 5u) ? (idx - off2) : sbir_spine::NONE_U32;
            }
        }
    }
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "Usage: sbir_spine_hip_host <sbir_spine_gfx1100.hsaco> [out.json] [sm80_float_ops]\n");
        return 2;
    }
    const char* hsaco_path = argv[1];
    const char* out_json_path = (argc >= 3) ? argv[2] : nullptr;
    uint32_t sm80_float_ops = (argc >= 4) ? static_cast<uint32_t>(std::strtoul(argv[3], nullptr, 10)) : 0u;

    constexpr uint32_t NUM_DECLS = 256u;
    constexpr uint32_t NUM_TRAJS = 65536u;
    constexpr uint32_t NUM_STEPS = 64u;
    constexpr uint64_t SEED = 20261126ULL;
    constexpr uint32_t NUM_EXPRS = 262144u;
    constexpr uint32_t TABLE_SIZE = 524288u;
    constexpr uint32_t TABLE_MASK = TABLE_SIZE - 1u;

    std::vector<sbir_spine::SpineDeclNode> decls;
    std::vector<sbir_spine::SpineEdge> edges;
    std::vector<sbir_spine::SpineExpr> exprs;
    generate_synthetic_slop_dag(SEED, NUM_DECLS, NUM_EXPRS, decls, edges, exprs);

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
    hipFunction_t fn_pareto = nullptr;
    hipFunction_t fn_clone = nullptr;
    HIP_CALL(hip, hip.hipModuleLoad(&module, hsaco_path));
    HIP_CALL(hip, hip.hipModuleGetFunction(&fn_pareto, module, "sbir_pareto_inline_kernel"));
    HIP_CALL(hip, hip.hipModuleGetFunction(&fn_clone, module, "sbir_clone_mine_kernel"));

    // --- Kernel 1: Pareto Inline Search ---
    void *d_decls = nullptr, *d_edges = nullptr, *d_pareto_out = nullptr;
    HIP_CALL(hip, hip.hipMalloc(&d_decls, decls.size() * sizeof(sbir_spine::SpineDeclNode)));
    HIP_CALL(hip, hip.hipMalloc(&d_edges, edges.size() * sizeof(sbir_spine::SpineEdge)));
    HIP_CALL(hip, hip.hipMalloc(&d_pareto_out, NUM_TRAJS * sizeof(sbir_spine::ParetoResult)));

    auto tp0 = std::chrono::steady_clock::now();
    HIP_CALL(hip, hip.hipMemcpyHtoD(d_decls, decls.data(), decls.size() * sizeof(sbir_spine::SpineDeclNode)));
    HIP_CALL(hip, hip.hipMemcpyHtoD(d_edges, edges.data(), edges.size() * sizeof(sbir_spine::SpineEdge)));
    HIP_CALL(hip, hip.hipMemset(d_pareto_out, 0, NUM_TRAJS * sizeof(sbir_spine::ParetoResult)));

    uint32_t block_dim_x = 64u;
    uint32_t grid_pareto = (NUM_TRAJS + block_dim_x - 1u) / block_dim_x;
    uint32_t num_decls_arg = NUM_DECLS;
    uint32_t num_trajs_arg = NUM_TRAJS;
    uint32_t num_steps_arg = NUM_STEPS;
    uint64_t seed_arg = SEED;
    void* pareto_args[] = {
        &d_decls, &d_edges, &num_decls_arg, &num_trajs_arg, &num_steps_arg,
        &seed_arg, &block_dim_x, &d_pareto_out
    };
    HIP_CALL(hip, hip.hipModuleLaunchKernel(
        fn_pareto, grid_pareto, 1, 1, block_dim_x, 1, 1, 0, nullptr, pareto_args, nullptr));
    HIP_CALL(hip, hip.hipDeviceSynchronize());

    std::vector<sbir_spine::ParetoResult> gpu_pareto(NUM_TRAJS);
    HIP_CALL(hip, hip.hipMemcpyDtoH(gpu_pareto.data(), d_pareto_out, NUM_TRAJS * sizeof(sbir_spine::ParetoResult)));
    auto tp1 = std::chrono::steady_clock::now();
    double pareto_gpu_ms = std::chrono::duration<double, std::milli>(tp1 - tp0).count();

    HIP_CALL(hip, hip.hipFree(d_decls));
    HIP_CALL(hip, hip.hipFree(d_edges));
    HIP_CALL(hip, hip.hipFree(d_pareto_out));

    // --- Kernel 2: Bottom-Up Clone Miner ---
    void *d_exprs = nullptr, *d_hashes = nullptr, *d_table = nullptr;
    HIP_CALL(hip, hip.hipMalloc(&d_exprs, exprs.size() * sizeof(sbir_spine::SpineExpr)));
    HIP_CALL(hip, hip.hipMalloc(&d_hashes, NUM_EXPRS * sizeof(uint64_t)));
    HIP_CALL(hip, hip.hipMalloc(&d_table, TABLE_SIZE * sizeof(sbir_spine::CloneBucket)));

    auto tc_gpu0 = std::chrono::steady_clock::now();
    HIP_CALL(hip, hip.hipMemcpyHtoD(d_exprs, exprs.data(), exprs.size() * sizeof(sbir_spine::SpineExpr)));
    HIP_CALL(hip, hip.hipMemset(d_hashes, 0, NUM_EXPRS * sizeof(uint64_t)));
    HIP_CALL(hip, hip.hipMemset(d_table, 0, TABLE_SIZE * sizeof(sbir_spine::CloneBucket)));

    uint32_t grid_clone = (NUM_EXPRS + block_dim_x - 1u) / block_dim_x;
    uint32_t num_exprs_arg = NUM_EXPRS;
    uint32_t min_d = sbir_spine::CLONE_MIN_DEPTH;
    uint32_t max_d = sbir_spine::CLONE_MAX_DEPTH;
    uint32_t tbl_mask_arg = TABLE_MASK;
    void* clone_args[] = {
        &d_exprs, &num_exprs_arg, &min_d, &max_d, &tbl_mask_arg,
        &block_dim_x, &d_hashes, &d_table
    };
    HIP_CALL(hip, hip.hipModuleLaunchKernel(
        fn_clone, grid_clone, 1, 1, block_dim_x, 1, 1, 0, nullptr, clone_args, nullptr));
    HIP_CALL(hip, hip.hipDeviceSynchronize());

    std::vector<uint64_t> gpu_hashes(NUM_EXPRS);
    std::vector<sbir_spine::CloneBucket> gpu_table(TABLE_SIZE);
    HIP_CALL(hip, hip.hipMemcpyDtoH(gpu_hashes.data(), d_hashes, NUM_EXPRS * sizeof(uint64_t)));
    HIP_CALL(hip, hip.hipMemcpyDtoH(gpu_table.data(), d_table, TABLE_SIZE * sizeof(sbir_spine::CloneBucket)));
    auto tc_gpu1 = std::chrono::steady_clock::now();
    double clone_gpu_ms = std::chrono::duration<double, std::milli>(tc_gpu1 - tc_gpu0).count();

    HIP_CALL(hip, hip.hipFree(d_exprs));
    HIP_CALL(hip, hip.hipFree(d_hashes));
    HIP_CALL(hip, hip.hipFree(d_table));
    HIP_CALL(hip, hip.hipModuleUnload(module));

    // Find global best Pareto result
    sbir_spine::ParetoResult best = gpu_pareto[0];
    for (uint32_t i = 1; i < NUM_TRAJS; ++i) {
        if (gpu_pareto[i].net_expr_save > best.net_expr_save ||
            (gpu_pareto[i].net_expr_save == best.net_expr_save &&
             gpu_pareto[i].net_byte_save > best.net_byte_save)) {
            best = gpu_pareto[i];
        }
    }

    // 2. Full Deterministic CPU Replay (Consumer GPU SDC Guard)
    uint32_t mismatches = 0u;
    auto treplay0 = std::chrono::steady_clock::now();

    // Verify all 65,536 GPU Pareto masks against CPU eval_inline_mask
    for (uint32_t i = 0; i < NUM_TRAJS; ++i) {
        int64_t ce = 0, cb = 0;
        uint32_t ci = 0, cc = 0;
        sbir_spine::eval_inline_mask(decls.data(), edges.data(), NUM_DECLS, gpu_pareto[i].mask, ce, cb, ci, cc);
        if (ce != gpu_pareto[i].net_expr_save || cb != gpu_pareto[i].net_byte_save ||
            ci != gpu_pareto[i].inlined_count || cc != gpu_pareto[i].cascade_count) {
            if (mismatches < 10u) {
                std::fprintf(stderr, "PARETO MASK MISMATCH traj %u\n", i);
            }
            mismatches++;
        }
    }

    // Full step-by-step trajectory replay for winning trajectory + first 256 trajectories
    for (uint32_t k = 0; k <= 256u; ++k) {
        uint32_t tid = (k == 256u) ? best.traj_id : k;
        sbir_spine::ParetoResult cpu_r = replay_pareto_traj_cpu(
            decls.data(), edges.data(), NUM_DECLS, tid, NUM_STEPS, SEED);
        const sbir_spine::ParetoResult& gpu_r = gpu_pareto[tid];
        if (cpu_r.net_expr_save != gpu_r.net_expr_save ||
            cpu_r.net_byte_save != gpu_r.net_byte_save ||
            cpu_r.inlined_count != gpu_r.inlined_count ||
            cpu_r.cascade_count != gpu_r.cascade_count ||
            cpu_r.step_id != gpu_r.step_id ||
            std::memcmp(cpu_r.mask, gpu_r.mask, sizeof(cpu_r.mask)) != 0) {
            if (mismatches < 10u) {
                std::fprintf(stderr, "PARETO TRAJ MISMATCH tid=%u\n", tid);
            }
            mismatches++;
        }
    }

    // Full CPU bottom-up subtree hash replay across all 262,144 SpineExpr nodes
    struct CpuCloneAgg {
        uint32_t count = 0;
        uint32_t first_decl = 0;
        uint32_t cross_decls = 0;
    };
    std::unordered_map<uint64_t, CpuCloneAgg> cpu_clones;
    cpu_clones.reserve(NUM_EXPRS / 2);
    uint32_t eligible_nodes = 0u;

    for (uint32_t i = 0; i < NUM_EXPRS; ++i) {
        uint64_t ch = 0ULL;
        uint32_t cd = 0u;
        sbir_spine::compute_subtree_hash_and_depth(exprs.data(), NUM_EXPRS, i, ch, cd);
        if (ch != gpu_hashes[i]) {
            if (mismatches < 10u) {
                std::fprintf(stderr, "CLONE HASH MISMATCH node %u: cpu=%llu gpu=%llu\n",
                             i, static_cast<unsigned long long>(ch), static_cast<unsigned long long>(gpu_hashes[i]));
            }
            mismatches++;
        }
        if (cd >= sbir_spine::CLONE_MIN_DEPTH && cd <= sbir_spine::CLONE_MAX_DEPTH && ch != 0ULL) {
            eligible_nodes++;
            uint32_t decl_tag = ((exprs[i].kind_flags >> 16) & 0xFFFFu) + 1u;
            auto& agg = cpu_clones[ch];
            agg.count++;
            if (agg.first_decl == 0u) agg.first_decl = decl_tag;
            else if (agg.first_decl != decl_tag) agg.cross_decls = 1u;
        }
    }

    uint32_t unique_subtrees = 0u;
    uint32_t cross_decl_groups = 0u;
    uint32_t cross_decl_instances = 0u;
    uint32_t gpu_eligible_sum = 0u;

    for (uint32_t s = 0; s < TABLE_SIZE; ++s) {
        const auto& b = gpu_table[s];
        if (b.hash == 0ULL) continue;
        unique_subtrees++;
        gpu_eligible_sum += b.count;
        auto it = cpu_clones.find(b.hash);
        if (it == cpu_clones.end() || it->second.count != b.count || it->second.cross_decls != b.cross_decls) {
            if (mismatches < 10u) {
                std::fprintf(stderr, "CLONE BUCKET MISMATCH slot=%u hash=%llu gpu=(%u,%u)\n",
                             s, static_cast<unsigned long long>(b.hash), b.count, b.cross_decls);
            }
            mismatches++;
        }
        if (b.cross_decls != 0u && b.count >= 2u) {
            cross_decl_groups++;
            cross_decl_instances += b.count;
        }
    }
    if (gpu_eligible_sum != eligible_nodes) {
        std::fprintf(stderr, "CLONE TOTAL COUNT MISMATCH: cpu=%u gpu=%u\n", eligible_nodes, gpu_eligible_sum);
        mismatches++;
    }

    auto treplay1 = std::chrono::steady_clock::now();
    double cpu_replay_ms = std::chrono::duration<double, std::milli>(treplay1 - treplay0).count();
    double total_gpu_ms = pareto_gpu_ms + clone_gpu_ms;
    uint64_t pareto_evals = static_cast<uint64_t>(NUM_TRAJS) * static_cast<uint64_t>(NUM_STEPS);

    char json_buf[2048];
    std::snprintf(
        json_buf, sizeof(json_buf),
        "{\n"
        "  \"backend\": \"AMD_HIP\",\n"
        "  \"device\": \"%s\",\n"
        "  \"pareto_decls\": %u,\n"
        "  \"pareto_trajs\": %u,\n"
        "  \"pareto_steps\": %u,\n"
        "  \"pareto_evals\": %llu,\n"
        "  \"best_traj_id\": %u,\n"
        "  \"best_step_id\": %u,\n"
        "  \"best_net_expr_save\": %lld,\n"
        "  \"best_net_byte_save\": %lld,\n"
        "  \"best_inlined_count\": %u,\n"
        "  \"best_cascade_count\": %u,\n"
        "  \"clone_nodes_scanned\": %u,\n"
        "  \"clone_depth_min\": %u,\n"
        "  \"clone_depth_max\": %u,\n"
        "  \"clone_eligible_nodes\": %u,\n"
        "  \"clone_unique_subtrees\": %u,\n"
        "  \"clone_cross_decl_groups\": %u,\n"
        "  \"clone_cross_decl_instances\": %u,\n"
        "  \"pareto_gpu_ms\": %.3f,\n"
        "  \"clone_gpu_ms\": %.3f,\n"
        "  \"total_gpu_ms\": %.3f,\n"
        "  \"cpu_replay_ms\": %.3f,\n"
        "  \"cpu_gpu_mismatches\": %u,\n"
        "  \"cuda_sm80_float_ops\": %u\n"
        "}\n",
        dev_name,
        NUM_DECLS, NUM_TRAJS, NUM_STEPS, static_cast<unsigned long long>(pareto_evals),
        best.traj_id, best.step_id,
        static_cast<long long>(best.net_expr_save), static_cast<long long>(best.net_byte_save),
        best.inlined_count, best.cascade_count,
        NUM_EXPRS, sbir_spine::CLONE_MIN_DEPTH, sbir_spine::CLONE_MAX_DEPTH,
        eligible_nodes, unique_subtrees, cross_decl_groups, cross_decl_instances,
        pareto_gpu_ms, clone_gpu_ms, total_gpu_ms, cpu_replay_ms,
        mismatches, sm80_float_ops
    );

    std::printf("%s", json_buf);
    if (out_json_path != nullptr) {
        std::ofstream ofs(out_json_path, std::ios::binary);
        if (ofs) ofs << json_buf;
    }

    if (mismatches != 0u) {
        std::fprintf(stderr, "FATAL: %u CPU/GPU mismatches detected!\n", mismatches);
        return 1;
    }
    return 0;
}
