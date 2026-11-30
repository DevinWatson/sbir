// sbir_spine_abi.h — Single-source portable pure-integer ABI & hash primitives
// for the SBIR Proof-Spine Optimizer (Pareto Inline Search + Bottom-Up Clone Miner).
//
// Compiles identically under:
//   - AMD ROCm HIP (`clang++ -x hip -nogpuinc -nogpulib -DSBIR_HIP_NOGPUINC`)
//   - NVIDIA CUDA  (`clang++ -x cuda -nocudainc -nocudalib -DSBIR_CUDA_NOCUDAINC`)
//   - Host C++17   (`g++` / `clang++`, CPU deterministic replay)
//
// Invariants:
//   - ZERO floating-point types, literals, ops, or <cmath>/<math.h>
//   - ZERO divisions or modulo ops in device code
//   - Bit-identical 64-bit mixing and PRNG across CPU, AMD HIP, and NVIDIA CUDA

#pragma once

#include <stdint.h>
#include <stddef.h>

#if defined(SBIR_HIP_NOGPUINC) || defined(SBIR_CUDA_NOCUDAINC)
#ifndef __host__
#define __host__ __attribute__((host))
#endif
#ifndef __device__
#define __device__ __attribute__((device))
#endif
#ifndef __global__
#define __global__ __attribute__((global))
#endif
#endif

#if defined(__HIPCC__) || defined(__CUDACC__) || defined(__CUDA__) || defined(SBIR_HIP_NOGPUINC) || defined(SBIR_CUDA_NOCUDAINC)
#define SBIR_SPINE_HD __host__ __device__
#define SBIR_SPINE_GLOBAL __global__
#else
#define SBIR_SPINE_HD
#define SBIR_SPINE_GLOBAL
#endif

namespace sbir_spine {

static constexpr uint32_t NONE_U32 = 0xFFFFFFFFu;
static constexpr uint32_t MAX_PARETO_DECLS = 256u;
static constexpr uint32_t CLONE_MIN_DEPTH = 3u;
static constexpr uint32_t CLONE_MAX_DEPTH = 8u;

// DeclNode flags
static constexpr uint32_t DECL_FLAG_HOT_CANDIDATE = 1u << 0;
static constexpr uint32_t DECL_FLAG_ROOT_PINNED   = 1u << 1;

// 16-byte flat expression DAG node
struct SpineExpr {
    uint32_t kind_flags; // [0..7]: kind, [8..15]: arity/flags, [16..31]: decl_id
    uint32_t lhs;        // left child index or NONE_U32
    uint32_t rhs;        // right child index or NONE_U32
    uint32_t payload;    // binder/const/tag payload
};
static_assert(sizeof(SpineExpr) == 16, "SpineExpr must be 16 bytes");

// 32-byte declaration call-graph node
struct SpineDeclNode {
    uint32_t decl_id;     // 0..255
    uint32_t expr_count;  // Expr nodes in body
    uint32_t byte_size;   // serialized bytes
    uint32_t ref_count;   // incoming call sites
    uint32_t edge_offset; // start index in SpineEdge[]
    uint32_t edge_count;  // outgoing call edges
    uint32_t inline_cost; // call-site overhead saved per inlined call
    uint32_t flags;       // DECL_FLAG_*
};
static_assert(sizeof(SpineDeclNode) == 32, "SpineDeclNode must be 32 bytes");

// 8-byte directed call-graph edge
struct SpineEdge {
    uint32_t callee_id;  // target decl_id
    uint32_t call_count; // multiplicity
};
static_assert(sizeof(SpineEdge) == 8, "SpineEdge must be 8 bytes");

// 64-byte Pareto trajectory best result (256-bit inline mask + savings)
struct ParetoResult {
    uint64_t mask[4];       // 256-bit mask of inlined candidate decl_ids
    int64_t  net_expr_save; // net Expr reduction
    int64_t  net_byte_save; // net byte reduction
    uint32_t inlined_count; // number of inlined candidates
    uint32_t cascade_count; // single-use callees eliminated by cascade
    uint32_t traj_id;       // trajectory id
    uint32_t step_id;       // step id within trajectory
};
static_assert(sizeof(ParetoResult) == 64, "ParetoResult must be 64 bytes");

// 32-byte open-addressed clone hash bucket
struct CloneBucket {
    uint64_t hash;        // 64-bit structural hash (0 = empty)
    uint32_t count;       // total occurrences
    uint32_t first_decl;  // (decl_id + 1) of first observer, 0 = unset
    uint32_t cross_decls; // 1 if observed across >= 2 distinct decl_ids, else 0
    uint32_t rep_node;    // representative SpineExpr index
    uint32_t depth;       // subtree depth (3..8)
    uint32_t reserved;    // padding to 32 bytes
};
static_assert(sizeof(CloneBucket) == 32, "CloneBucket must be 32 bytes");

// ============================================================================
// Pure-integer 64-bit mixing & PRNG (zero floats, zero divisions)
// ============================================================================

SBIR_SPINE_HD static inline uint64_t splitmix64(uint64_t& state) {
    state += 0x9E3779B97F4A7C15ULL;
    uint64_t z = state;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

SBIR_SPINE_HD static inline uint64_t mix64(uint64_t x, uint64_t key) {
    uint64_t z = x ^ key;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

// Fast division-free bounded range: returns value in [0, limit) for limit > 0
SBIR_SPINE_HD static inline uint32_t fast_range_u32(uint32_t rnd, uint32_t limit) {
    return static_cast<uint32_t>((static_cast<uint64_t>(rnd) * static_cast<uint64_t>(limit)) >> 32);
}

// Bitmask helpers for 256-bit inline mask
SBIR_SPINE_HD static inline bool mask_get(const uint64_t mask[4], uint32_t idx) {
    return ((mask[idx >> 6] >> (idx & 63u)) & 1ULL) != 0ULL;
}

SBIR_SPINE_HD static inline void mask_flip(uint64_t mask[4], uint32_t idx) {
    mask[idx >> 6] ^= (1ULL << (idx & 63u));
}

// Evaluate a 256-bit inline mask over a call graph of <= 256 declarations.
// Pure integer, order-independent, deterministic across CPU / HIP / CUDA.
SBIR_SPINE_HD static inline void eval_inline_mask(
    const SpineDeclNode* decls,
    const SpineEdge* edges,
    uint32_t num_decls,
    const uint64_t mask[4],
    int64_t& out_expr_save,
    int64_t& out_byte_save,
    uint32_t& out_inlined,
    uint32_t& out_cascades
) {
    uint32_t n = (num_decls <= MAX_PARETO_DECLS) ? num_decls : MAX_PARETO_DECLS;
    uint32_t reduced_refs[MAX_PARETO_DECLS];
    for (uint32_t i = 0; i < n; ++i) {
        reduced_refs[i] = 0u;
    }

    int64_t expr_save = 0;
    int64_t byte_save = 0;
    uint32_t inlined = 0u;

    for (uint32_t i = 0; i < n; ++i) {
        const SpineDeclNode& d = decls[i];
        if ((d.flags & DECL_FLAG_ROOT_PINNED) != 0u) continue;
        if (!mask_get(mask, i)) continue;

        inlined++;
        int64_t ec = static_cast<int64_t>(d.expr_count);
        int64_t bs = static_cast<int64_t>(d.byte_size);
        int64_t rc = static_cast<int64_t>(d.ref_count);
        int64_t ic = static_cast<int64_t>(d.inline_cost);

        // Eliminating d's own decl saves ec + call-site overhead, minus duplicated body
        expr_save += ec + ic * rc - rc * ec;
        byte_save += bs + (ic * 16LL) * rc - rc * bs;

        // Exposed call sites from d can trigger single-use cascade elimination on callees
        for (uint32_t e = 0; e < d.edge_count; ++e) {
            const SpineEdge& edge = edges[d.edge_offset + e];
            if (edge.callee_id < n) {
                reduced_refs[edge.callee_id] += edge.call_count;
            }
        }
    }

    uint32_t cascades = 0u;
    for (uint32_t c = 0; c < n; ++c) {
        if (mask_get(mask, c)) continue;
        const SpineDeclNode& dc = decls[c];
        if ((dc.flags & DECL_FLAG_ROOT_PINNED) != 0u) continue;
        if (reduced_refs[c] > 0u && dc.ref_count <= reduced_refs[c] + 1u) {
            cascades++;
            expr_save += static_cast<int64_t>(dc.expr_count) + static_cast<int64_t>(dc.inline_cost);
            byte_save += static_cast<int64_t>(dc.byte_size) + static_cast<int64_t>(dc.inline_cost) * 16LL;
        }
    }

    out_expr_save = expr_save;
    out_byte_save = byte_save;
    out_inlined = inlined;
    out_cascades = cascades;
}

// Compute bottom-up structural subtree hash and depth (clamped at CLONE_MAX_DEPTH + 1)
// using an explicit fixed-size iterative stack (zero recursion, zero heap).
// Masks out decl_id (bits 16..31 of kind_flags) so identical subtrees across different
// declarations hash identically.
SBIR_SPINE_HD static inline void compute_subtree_hash_and_depth(
    const SpineExpr* exprs,
    uint32_t num_exprs,
    uint32_t root_idx,
    uint64_t& out_hash,
    uint32_t& out_depth
) {
    if (root_idx >= num_exprs) {
        out_hash = 0ULL;
        out_depth = 0u;
        return;
    }

    // Explicit post-order traversal stack up to depth CLONE_MAX_DEPTH + 1 (9)
    static constexpr uint32_t STACK_CAP = 16u;
    uint32_t stk_node[STACK_CAP];
    uint8_t  stk_state[STACK_CAP]; // 0 = visit lhs, 1 = visit rhs, 2 = combine
    uint64_t stk_lhash[STACK_CAP];
    uint32_t stk_ldepth[STACK_CAP];
    uint64_t stk_rhash[STACK_CAP];
    uint32_t stk_rdepth[STACK_CAP];

    int32_t sp = 0;
    stk_node[0] = root_idx;
    stk_state[0] = 0u;
    stk_lhash[0] = 0ULL;
    stk_ldepth[0] = 0u;
    stk_rhash[0] = 0ULL;
    stk_rdepth[0] = 0u;

    uint64_t ret_hash = 0ULL;
    uint32_t ret_depth = 0u;

    while (sp >= 0) {
        uint32_t idx = stk_node[sp];
        const SpineExpr& node = exprs[idx];
        uint8_t st = stk_state[sp];

        if (st == 0u) {
            stk_state[sp] = 1u;
            if (node.lhs != NONE_U32 && node.lhs < num_exprs) {
                if (sp + 1 >= static_cast<int32_t>(STACK_CAP)) {
                    // Exceeded depth cap -> truncate cleanly
                    stk_lhash[sp] = 0x517CC1B727220A95ULL;
                    stk_ldepth[sp] = CLONE_MAX_DEPTH + 1u;
                } else {
                    sp++;
                    stk_node[sp] = node.lhs;
                    stk_state[sp] = 0u;
                    stk_lhash[sp] = 0ULL;
                    stk_ldepth[sp] = 0u;
                    stk_rhash[sp] = 0ULL;
                    stk_rdepth[sp] = 0u;
                }
            }
            continue;
        }

        if (st == 1u) {
            stk_state[sp] = 2u;
            if (node.rhs != NONE_U32 && node.rhs < num_exprs) {
                if (sp + 1 >= static_cast<int32_t>(STACK_CAP)) {
                    stk_rhash[sp] = 0x9E3779B97F4A7C15ULL;
                    stk_rdepth[sp] = CLONE_MAX_DEPTH + 1u;
                } else {
                    sp++;
                    stk_node[sp] = node.rhs;
                    stk_state[sp] = 0u;
                    stk_lhash[sp] = 0ULL;
                    stk_ldepth[sp] = 0u;
                    stk_rhash[sp] = 0ULL;
                    stk_rdepth[sp] = 0u;
                }
            }
            continue;
        }

        // st == 2: combine children
        uint32_t structural_kind = node.kind_flags & 0xFFFFu;
        uint64_t h = mix64(static_cast<uint64_t>(structural_kind), 0xA0761D6478BD642FULL);
        h = mix64(h ^ static_cast<uint64_t>(node.payload), 0xE7037ED1A0B428DBULL);
        h = mix64(h ^ stk_lhash[sp], 0x8EBC6AF09C88C6E3ULL);
        h = mix64(h ^ stk_rhash[sp], 0x589965CC75374CC3ULL);
        if (h == 0ULL) h = 1ULL; // reserve 0 for empty hash table slot

        uint32_t max_c = (stk_ldepth[sp] > stk_rdepth[sp]) ? stk_ldepth[sp] : stk_rdepth[sp];
        uint32_t d = max_c + 1u;
        if (d > CLONE_MAX_DEPTH + 1u) d = CLONE_MAX_DEPTH + 1u;

        ret_hash = h;
        ret_depth = d;
        sp--;
        if (sp >= 0) {
            if (stk_state[sp] == 1u) {
                stk_lhash[sp] = ret_hash;
                stk_ldepth[sp] = ret_depth;
            } else {
                stk_rhash[sp] = ret_hash;
                stk_rdepth[sp] = ret_depth;
            }
        }
    }

    out_hash = ret_hash;
    out_depth = ret_depth;
}

} // namespace sbir_spine
