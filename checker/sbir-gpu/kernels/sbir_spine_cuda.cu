// sbir_spine_cuda.cu — Pure-integer NVIDIA CUDA `sm_80` kernels for SBIR Proof-Spine Optimizer
// Compiles on Clang/ROCm 6.4 to LLVM IR (`sm_80`) with ZERO floating-point instructions:
//   clang++.exe -x cuda --cuda-device-only --cuda-gpu-arch=sm_80 -emit-llvm -S
//     -nocudainc -nocudalib -DSBIR_CUDA_NOCUDAINC -O3 -std=c++17
//     sbir_spine_cuda.cu -o sbir_spine_sm80.ll

#include "sbir_spine_abi.h"

namespace {

__device__ static inline uint32_t get_global_tid(uint32_t block_dim_x) {
#if defined(SBIR_CUDA_NOCUDAINC)
    return __nvvm_read_ptx_sreg_ctaid_x() * block_dim_x + __nvvm_read_ptx_sreg_tid_x();
#else
    return blockIdx.x * block_dim_x + threadIdx.x;
#endif
}

} // namespace

extern "C" __global__ void sbir_pareto_inline_kernel(
    const sbir_spine::SpineDeclNode* decls,
    const sbir_spine::SpineEdge* edges,
    uint32_t num_decls,
    uint32_t num_trajs,
    uint32_t num_steps,
    uint64_t seed,
    uint32_t block_dim_x,
    sbir_spine::ParetoResult* out_results
) {
    uint32_t tid = get_global_tid(block_dim_x);
    if (tid >= num_trajs) return;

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

    out_results[tid] = best;
}

extern "C" __global__ void sbir_clone_mine_kernel(
    const sbir_spine::SpineExpr* exprs,
    uint32_t num_exprs,
    uint32_t min_depth,
    uint32_t max_depth,
    uint32_t table_mask,
    uint32_t block_dim_x,
    uint64_t* out_hashes,
    sbir_spine::CloneBucket* out_table
) {
    uint32_t tid = get_global_tid(block_dim_x);
    if (tid >= num_exprs) return;

    uint64_t h = 0ULL;
    uint32_t depth = 0u;
    sbir_spine::compute_subtree_hash_and_depth(exprs, num_exprs, tid, h, depth);
    out_hashes[tid] = h;

    if (depth < min_depth || depth > max_depth || h == 0ULL) return;

    uint32_t decl_id = (exprs[tid].kind_flags >> 16) & 0xFFFFu;
    uint32_t decl_tag = decl_id + 1u;

    uint32_t slot = static_cast<uint32_t>(h) & table_mask;
    for (uint32_t probe = 0u; probe < 64u; ++probe) {
        uint64_t expected = 0ULL;
        bool won = __atomic_compare_exchange_n(
            &out_table[slot].hash, &expected, h, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED);
        if (won || expected == h) {
            __atomic_fetch_add(&out_table[slot].count, 1u, __ATOMIC_RELAXED);
            uint32_t exp_decl = 0u;
            if (!__atomic_compare_exchange_n(
                    &out_table[slot].first_decl, &exp_decl, decl_tag, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
                if (exp_decl != decl_tag) {
                    __atomic_store_n(&out_table[slot].cross_decls, 1u, __ATOMIC_RELAXED);
                }
            }
            if (won) {
                out_table[slot].rep_node = tid;
                out_table[slot].depth = depth;
            }
            break;
        }
        slot = (slot + 1u) & table_mask;
    }
}
