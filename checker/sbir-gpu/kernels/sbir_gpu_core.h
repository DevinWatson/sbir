// sbir_gpu_core.h — Single-source portable pure-integer SBIR v1 proof & VM checker
// Compiles identically under:
//   - AMD ROCm HIP (`hipcc`, __HIPCC__)
//   - NVIDIA CUDA  (`nvcc`,  __CUDACC__)
//   - Host C++17   (`clang++` / `g++`, CPU reference)
//
// Invariants:
//   - ZERO floating-point operations (no float, no double, no fast-math)
//   - ZERO heap allocation inside device/check functions
//   - Zero-copy reads directly from the 16-byte-aligned flat `.sbir` v1 buffer
//   - Overflow / budget exhaustion / static GPU cap -> VERDICT_INCONCLUSIVE (2), NEVER ACCEPT (0)

#pragma once

#include <stdint.h>
#include <stddef.h>

#if defined(__HIPCC__) || defined(__CUDACC__) || defined(__CUDA__)
#define SBIR_HD __host__ __device__
#define SBIR_GLOBAL __global__
#else
#define SBIR_HD
#define SBIR_GLOBAL
#endif

namespace sbir_gpu {

static constexpr uint32_t HEADER_SIZE = 128;
static constexpr uint32_t SECTION_COUNT = 11;
static constexpr uint32_t SECTION_ENTRY_SIZE = 64;
static constexpr uint32_t NONE_U32 = 0xFFFFFFFFu;

static constexpr uint32_t SEC_LEVELS = 0;
static constexpr uint32_t SEC_LISTS = 1;
static constexpr uint32_t SEC_LIMBS = 2;
static constexpr uint32_t SEC_BITSTRINGS = 3;
static constexpr uint32_t SEC_DYADICS = 4;
static constexpr uint32_t SEC_NODES = 5;
static constexpr uint32_t SEC_DEPS = 6;
static constexpr uint32_t SEC_ENGINE_TABLE = 7;
static constexpr uint32_t SEC_VM_CODE = 8;
static constexpr uint32_t SEC_CONTEXTS = 9;
static constexpr uint32_t SEC_STEPS = 10;

// Static device limits (exceeding these returns INCONCLUSIVE / DEVICE_LIMIT -> CPU fallback)
static constexpr uint32_t GPU_MAX_LIMBS = 16;   // 512 bits per limb value on GPU
static constexpr uint32_t GPU_MAX_REGS = 32;    // 32 SSA registers per E_EVAL slice

// Arena-compatible verdicts
static constexpr uint32_t VERDICT_ACCEPT = 0;
static constexpr uint32_t VERDICT_REJECT = 1;
static constexpr uint32_t VERDICT_INCONCLUSIVE = 2;

// Detailed status codes
static constexpr uint32_t CODE_OK = 0;
static constexpr uint32_t CODE_BAD_REF = 1;
static constexpr uint32_t CODE_STRATUM_ORDER = 2;
static constexpr uint32_t CODE_PREMISE_MISMATCH = 3;
static constexpr uint32_t CODE_UNKNOWN_RULE = 4;
static constexpr uint32_t CODE_VM_BAD_PROG = 5;
static constexpr uint32_t CODE_VM_TYPE_MISMATCH = 6;
static constexpr uint32_t CODE_VM_VALUE_MISMATCH = 7;
static constexpr uint32_t CODE_STEP_BUDGET = 100;
static constexpr uint32_t CODE_LIMB_OVERFLOW = 101;
static constexpr uint32_t CODE_DEVICE_LIMIT = 102;
static constexpr uint32_t CODE_NOT_CHECKED = 103;  // rule present, content not checked on this backend
static constexpr uint32_t CODE_BAD_BUILTIN = 104;   // malformed DEP_FLAG_BUILTIN dependency (errata 1)

// Errata 1 (2026-11-27, spec/RULE_TABLE_v1.md §2a): builtin designations.
static constexpr uint32_t DEP_FLAG_BUILTIN = 1u << 5;
static constexpr uint32_t BUILTIN_NAT = 1;
static constexpr uint32_t BUILTIN_BITSTRING = 2;
static constexpr uint32_t BUILTIN_DYADIC = 3;
static constexpr uint32_t BUILTIN_NAT_OP_BASE = 16;

struct StepVerdict {
    uint32_t status; // 0=Accept, 1=Reject, 2=Inconclusive
    uint32_t code;
};

struct SectionInfo {
    uint32_t count;
    uint32_t offset;
    uint32_t byte_len;
};

SBIR_HD static inline uint16_t rd_u16(const uint8_t* p, uint32_t o) {
    return static_cast<uint16_t>(p[o]) | (static_cast<uint16_t>(p[o + 1]) << 8);
}

SBIR_HD static inline uint32_t rd_u32(const uint8_t* p, uint32_t o) {
    return static_cast<uint32_t>(p[o])
        | (static_cast<uint32_t>(p[o + 1]) << 8)
        | (static_cast<uint32_t>(p[o + 2]) << 16)
        | (static_cast<uint32_t>(p[o + 3]) << 24);
}

SBIR_HD static inline int32_t rd_i32(const uint8_t* p, uint32_t o) {
    return static_cast<int32_t>(rd_u32(p, o));
}

SBIR_HD static inline uint64_t rd_u64(const uint8_t* p, uint32_t o) {
    return static_cast<uint64_t>(rd_u32(p, o))
        | (static_cast<uint64_t>(rd_u32(p, o + 4)) << 32);
}

SBIR_HD static inline SectionInfo get_sec(const uint8_t* buf, uint32_t kind) {
    uint32_t base = HEADER_SIZE + kind * SECTION_ENTRY_SIZE;
    SectionInfo s;
    s.count = rd_u32(buf, base + 8);
    s.offset = static_cast<uint32_t>(rd_u64(buf, base + 16));
    s.byte_len = static_cast<uint32_t>(rd_u64(buf, base + 24));
    return s;
}

// ============================================================================
// Fixed-capacity pure-integer BigNat / BigInt / BitString / DyadicBall
// ============================================================================

struct GpuNat {
    uint32_t len;
    uint32_t w[GPU_MAX_LIMBS];

    SBIR_HD void set_zero() { len = 0; }

    SBIR_HD void normalize() {
        while (len > 0 && w[len - 1] == 0) len--;
    }

    SBIR_HD bool is_zero() const { return len == 0; }

    SBIR_HD uint32_t bit_len() const {
        if (len == 0) return 0;
        uint32_t hi = w[len - 1];
        uint32_t b = 0;
        while (hi > 0) { hi >>= 1; b++; }
        return (len - 1) * 32 + b;
    }
};

SBIR_HD static inline int nat_cmp(const GpuNat& a, const GpuNat& b) {
    if (a.len != b.len) return (a.len < b.len) ? -1 : 1;
    for (int i = static_cast<int>(a.len) - 1; i >= 0; --i) {
        if (a.w[i] != b.w[i]) return (a.w[i] < b.w[i]) ? -1 : 1;
    }
    return 0;
}

SBIR_HD static inline bool nat_add(const GpuNat& a, const GpuNat& b, uint32_t max_l, GpuNat& out) {
    uint32_t n = (a.len > b.len) ? a.len : b.len;
    uint32_t cap = (max_l < GPU_MAX_LIMBS) ? max_l : GPU_MAX_LIMBS;
    if (n > cap) return false;
    uint64_t carry = 0;
    for (uint32_t i = 0; i < n; ++i) {
        uint64_t av = (i < a.len) ? a.w[i] : 0;
        uint64_t bv = (i < b.len) ? b.w[i] : 0;
        uint64_t s = av + bv + carry;
        out.w[i] = static_cast<uint32_t>(s);
        carry = s >> 32;
    }
    out.len = n;
    if (carry != 0) {
        if (n >= cap) return false;
        out.w[n] = static_cast<uint32_t>(carry);
        out.len = n + 1;
    }
    out.normalize();
    return true;
}

SBIR_HD static inline void nat_sub_trunc(const GpuNat& a, const GpuNat& b, GpuNat& out) {
    if (nat_cmp(a, b) <= 0) {
        out.set_zero();
        return;
    }
    uint64_t borrow = 0;
    for (uint32_t i = 0; i < a.len; ++i) {
        uint64_t av = static_cast<uint64_t>(a.w[i]);
        uint64_t bv = (i < b.len) ? static_cast<uint64_t>(b.w[i]) : 0ULL;
        uint64_t sub = bv + borrow;
        if (av >= sub) {
            out.w[i] = static_cast<uint32_t>(av - sub);
            borrow = 0;
        } else {
            out.w[i] = static_cast<uint32_t>(((1ULL << 32) + av) - sub);
            borrow = 1;
        }
    }
    out.len = a.len;
    out.normalize();
}

SBIR_HD static inline bool nat_mul(const GpuNat& a, const GpuNat& b, uint32_t max_l, GpuNat& out) {
    if (a.is_zero() || b.is_zero()) {
        out.set_zero();
        return true;
    }
    uint32_t cap = (max_l < GPU_MAX_LIMBS) ? max_l : GPU_MAX_LIMBS;
    uint32_t need = a.len + b.len;
    if (need > cap + 1) return false;
    uint32_t tmp[GPU_MAX_LIMBS + 1];
    for (uint32_t i = 0; i < need; ++i) tmp[i] = 0;
    for (uint32_t i = 0; i < a.len; ++i) {
        uint64_t carry = 0;
        for (uint32_t j = 0; j < b.len; ++j) {
            uint64_t p = static_cast<uint64_t>(a.w[i]) * static_cast<uint64_t>(b.w[j])
                       + static_cast<uint64_t>(tmp[i + j]) + carry;
            tmp[i + j] = static_cast<uint32_t>(p);
            carry = p >> 32;
        }
        tmp[i + b.len] = static_cast<uint32_t>(carry);
    }
    uint32_t eff = need;
    while (eff > 0 && tmp[eff - 1] == 0) eff--;
    if (eff > cap) return false;
    out.len = eff;
    for (uint32_t i = 0; i < eff; ++i) out.w[i] = tmp[i];
    return true;
}

SBIR_HD static inline bool nat_shl(const GpuNat& a, uint32_t bits, uint32_t max_l, GpuNat& out) {
    if (a.is_zero() || bits == 0) {
        out = a;
        return true;
    }
    uint32_t cap = (max_l < GPU_MAX_LIMBS) ? max_l : GPU_MAX_LIMBS;
    if (bits > cap * 32u || a.bit_len() > cap * 32u - bits) return false;
    uint32_t ws = bits / 32;
    uint32_t bs = bits % 32;
    uint32_t need = a.len + ws + (bs ? 1u : 0u);
    if (need > cap) need = cap;
    for (uint32_t i = 0; i < cap; ++i) out.w[i] = 0;
    if (bs == 0) {
        for (uint32_t i = 0; i < a.len; ++i) out.w[ws + i] = a.w[i];
        out.len = a.len + ws;
    } else {
        uint32_t carry = 0;
        for (uint32_t i = 0; i < a.len; ++i) {
            out.w[ws + i] = (a.w[i] << bs) | carry;
            carry = a.w[i] >> (32 - bs);
        }
        out.len = a.len + ws;
        if (carry != 0) {
            if (out.len >= cap) return false;
            out.w[out.len++] = carry;
        }
    }
    out.normalize();
    return true;
}

SBIR_HD static inline void nat_shr(const GpuNat& a, uint32_t bits, GpuNat& out) {
    if (a.is_zero() || bits == 0) {
        out = a;
        return;
    }
    uint32_t ws = bits / 32u;
    uint32_t bs = bits % 32u;
    if (ws >= a.len) {
        out.set_zero();
        return;
    }
    uint32_t nl = a.len - ws;
    if (bs == 0) {
        for (uint32_t i = 0; i < nl; ++i) out.w[i] = a.w[i + ws];
    } else {
        for (uint32_t i = 0; i < nl; ++i) {
            uint32_t lo = a.w[i + ws] >> bs;
            uint32_t hi = (i + ws + 1 < a.len) ? (a.w[i + ws + 1] << (32u - bs)) : 0u;
            out.w[i] = lo | hi;
        }
    }
    out.len = nl;
    out.normalize();
}

SBIR_HD static inline bool nat_div_rem(const GpuNat& a, const GpuNat& b, uint32_t max_l, GpuNat& q, GpuNat& r) {
    uint32_t cap = (max_l < GPU_MAX_LIMBS) ? max_l : GPU_MAX_LIMBS;
    if (a.len > cap || b.len > cap) return false;
    if (b.is_zero()) { q.set_zero(); r = a; return true; }
    if (nat_cmp(a, b) < 0) { q.set_zero(); r = a; return true; }
    q.set_zero(); r.set_zero();
    for (uint32_t i = 0; i < a.len; ++i) q.w[i] = 0;
    q.len = a.len;
    uint32_t tbits = a.bit_len();
    for (uint32_t bi = tbits; bi > 0; --bi) {
        uint32_t k = bi - 1u;
        uint32_t bit = (a.w[k / 32u] >> (k % 32u)) & 1u;
        GpuNat rsh;
        if (!nat_shl(r, 1u, cap, rsh)) return false;
        r = rsh;
        if (bit != 0u) {
            if (r.len == 0u) { r.len = 1u; r.w[0] = 1u; }
            else { r.w[0] |= 1u; }
        }
        if (nat_cmp(r, b) >= 0) {
            GpuNat rsub;
            nat_sub_trunc(r, b, rsub);
            r = rsub;
            q.w[k / 32u] |= (1u << (k % 32u));
        }
    }
    q.normalize(); r.normalize();
    return true;
}

SBIR_HD static inline bool nat_gcd(const GpuNat& a_in, const GpuNat& b_in, uint32_t max_l, GpuNat& out) {
    GpuNat a = a_in, b = b_in, q, r;
    uint32_t guard = 0;
    while (!b.is_zero()) {
        if (++guard > 4096u) return false;
        if (!nat_div_rem(a, b, max_l, q, r)) return false;
        a = b; b = r;
    }
    out = a;
    return true;
}

SBIR_HD static inline bool nat_pow_u32(const GpuNat& base_in, uint32_t exp, uint32_t max_l, GpuNat& out) {
    GpuNat res, base = base_in, tmp;
    res.len = 1u; res.w[0] = 1u;
    while (exp > 0u) {
        if (exp & 1u) { if (!nat_mul(res, base, max_l, tmp)) return false; res = tmp; }
        exp >>= 1u;
        if (exp > 0u) { if (!nat_mul(base, base, max_l, tmp)) return false; base = tmp; }
    }
    out = res;
    return true;
}

struct GpuInt {
    uint8_t neg; // 0 = non-negative, 1 = negative
    GpuNat mag;

    SBIR_HD void set_zero() { neg = 0; mag.set_zero(); }
    SBIR_HD void fix_zero() { if (mag.is_zero()) neg = 0; }
};

SBIR_HD static inline int int_cmp(const GpuInt& a, const GpuInt& b) {
    if (a.neg != b.neg) return a.neg ? -1 : 1;
    int c = nat_cmp(a.mag, b.mag);
    return a.neg ? -c : c;
}

SBIR_HD static inline bool int_add(const GpuInt& a, const GpuInt& b, uint32_t max_l, GpuInt& out) {
    if (a.neg == b.neg) {
        out.neg = a.neg;
        if (!nat_add(a.mag, b.mag, max_l, out.mag)) return false;
        out.fix_zero();
        return true;
    }
    int c = nat_cmp(a.mag, b.mag);
    if (c == 0) {
        out.set_zero();
    } else if (c > 0) {
        out.neg = a.neg;
        nat_sub_trunc(a.mag, b.mag, out.mag);
    } else {
        out.neg = b.neg;
        nat_sub_trunc(b.mag, a.mag, out.mag);
    }
    out.fix_zero();
    return true;
}

SBIR_HD static inline bool int_sub(const GpuInt& a, const GpuInt& b, uint32_t max_l, GpuInt& out) {
    GpuInt nb = b;
    if (!nb.mag.is_zero()) nb.neg ^= 1;
    return int_add(a, nb, max_l, out);
}

SBIR_HD static inline bool int_mul(const GpuInt& a, const GpuInt& b, uint32_t max_l, GpuInt& out) {
    if (!nat_mul(a.mag, b.mag, max_l, out.mag)) return false;
    out.neg = a.neg ^ b.neg;
    out.fix_zero();
    return true;
}

SBIR_HD static inline bool int_shl(const GpuInt& a, uint32_t bits, uint32_t max_l, GpuInt& out) {
    if (!nat_shl(a.mag, bits, max_l, out.mag)) return false;
    out.neg = a.neg;
    out.fix_zero();
    return true;
}

struct GpuBitString {
    uint32_t bit_len;
    uint32_t words;
    uint32_t w[GPU_MAX_LIMBS];

    SBIR_HD void mask_top() {
        uint32_t rem = bit_len % 32;
        if (rem != 0 && words > 0) {
            w[words - 1] &= (1u << rem) - 1u;
        }
    }
};

SBIR_HD static inline bool bs_clmul(const GpuBitString& a, const GpuBitString& b, GpuBitString& out) {
    if (a.bit_len != b.bit_len) return false;
    out.bit_len = a.bit_len;
    out.words = a.words;
    for (uint32_t i = 0; i < out.words; ++i) out.w[i] = 0;
    for (uint32_t bit_a = 0; bit_a < a.bit_len; ++bit_a) {
        if (((a.w[bit_a / 32] >> (bit_a % 32)) & 1u) == 0u) continue;
        uint32_t ws = bit_a / 32;
        uint32_t bs = bit_a % 32;
        for (uint32_t j = 0; j < b.words; ++j) {
            uint32_t dst = j + ws;
            if (dst >= out.words) break;
            uint32_t bw = b.w[j];
            out.w[dst] ^= (bw << bs);
            if (bs != 0 && dst + 1 < out.words) {
                out.w[dst + 1] ^= (bw >> (32 - bs));
            }
        }
    }
    out.mask_top();
    return true;
}

struct GpuDyadic {
    GpuInt m;
    int32_t m_exp;
    GpuNat err;
    int32_t err_exp;
};

SBIR_HD static inline bool checked_shift_diff(int32_t hi, int32_t lo, uint32_t max_l, uint32_t& out) {
    int64_t diff = static_cast<int64_t>(hi) - static_cast<int64_t>(lo);
    uint32_t cap = (max_l < GPU_MAX_LIMBS) ? max_l : GPU_MAX_LIMBS;
    if (diff < 0 || diff > static_cast<int64_t>(cap) * 32LL) return false;
    out = static_cast<uint32_t>(diff);
    return true;
}

SBIR_HD static inline bool dy_add(const GpuDyadic& a, const GpuDyadic& b, uint32_t max_l, GpuDyadic& out) {
    int32_t me = (a.m_exp < b.m_exp) ? a.m_exp : b.m_exp;
    uint32_t s1, s2;
    if (!checked_shift_diff(a.m_exp, me, max_l, s1) || !checked_shift_diff(b.m_exp, me, max_l, s2)) return false;
    GpuInt m1, m2;
    if (!int_shl(a.m, s1, max_l, m1) || !int_shl(b.m, s2, max_l, m2)) return false;
    if (!int_add(m1, m2, max_l, out.m)) return false;
    out.m_exp = me;

    int32_t ee = (a.err_exp < b.err_exp) ? a.err_exp : b.err_exp;
    uint32_t es1, es2;
    if (!checked_shift_diff(a.err_exp, ee, max_l, es1) || !checked_shift_diff(b.err_exp, ee, max_l, es2)) return false;
    GpuNat e1, e2;
    if (!nat_shl(a.err, es1, max_l, e1) || !nat_shl(b.err, es2, max_l, e2)) return false;
    if (!nat_add(e1, e2, max_l, out.err)) return false;
    out.err_exp = ee;
    return true;
}

SBIR_HD static inline bool dy_sub(const GpuDyadic& a, const GpuDyadic& b, uint32_t max_l, GpuDyadic& out) {
    GpuDyadic nb = b;
    if (!nb.m.mag.is_zero()) nb.m.neg ^= 1;
    return dy_add(a, nb, max_l, out);
}

SBIR_HD static inline bool dy_mul(const GpuDyadic& a, const GpuDyadic& b, uint32_t max_l, GpuDyadic& out) {
    if (!int_mul(a.m, b.m, max_l, out.m)) return false;
    int64_t me64 = static_cast<int64_t>(a.m_exp) + static_cast<int64_t>(b.m_exp);
    int64_t e1_64 = static_cast<int64_t>(a.m_exp) + static_cast<int64_t>(b.err_exp);
    int64_t e2_64 = static_cast<int64_t>(b.m_exp) + static_cast<int64_t>(a.err_exp);
    int64_t e3_64 = static_cast<int64_t>(a.err_exp) + static_cast<int64_t>(b.err_exp);
    if (me64 < -2147483648LL || me64 > 2147483647LL) return false;
    if (e1_64 < -2147483648LL || e1_64 > 2147483647LL) return false;
    if (e2_64 < -2147483648LL || e2_64 > 2147483647LL) return false;
    if (e3_64 < -2147483648LL || e3_64 > 2147483647LL) return false;
    out.m_exp = static_cast<int32_t>(me64);

    int32_t e1 = static_cast<int32_t>(e1_64);
    int32_t e2 = static_cast<int32_t>(e2_64);
    int32_t e3 = static_cast<int32_t>(e3_64);
    int32_t ee = e1;
    if (e2 < ee) ee = e2;
    if (e3 < ee) ee = e3;

    GpuNat t1, t2, t3, t1s, t2s, t3s, sum12;
    if (!nat_mul(a.m.mag, b.err, max_l, t1)) return false;
    if (!nat_mul(b.m.mag, a.err, max_l, t2)) return false;
    if (!nat_mul(a.err, b.err, max_l, t3)) return false;
    uint32_t sh1, sh2, sh3;
    if (!checked_shift_diff(e1, ee, max_l, sh1)
        || !checked_shift_diff(e2, ee, max_l, sh2)
        || !checked_shift_diff(e3, ee, max_l, sh3)) return false;
    if (!nat_shl(t1, sh1, max_l, t1s)
        || !nat_shl(t2, sh2, max_l, t2s)
        || !nat_shl(t3, sh3, max_l, t3s)) return false;
    if (!nat_add(t1s, t2s, max_l, sum12) || !nat_add(sum12, t3s, max_l, out.err)) return false;
    out.err_exp = ee;
    return true;
}

SBIR_HD static inline bool dy_endpoints(const GpuDyadic& a, int32_t base, uint32_t max_l, GpuInt& lo, GpuInt& hi) {
    uint32_t sm, se;
    if (!checked_shift_diff(a.m_exp, base, max_l, sm) || !checked_shift_diff(a.err_exp, base, max_l, se)) return false;
    GpuInt ms;
    GpuNat es_nat;
    if (!int_shl(a.m, sm, max_l, ms) || !nat_shl(a.err, se, max_l, es_nat)) return false;
    GpuInt es;
    es.neg = 0;
    es.mag = es_nat;
    if (!int_sub(ms, es, max_l, lo) || !int_add(ms, es, max_l, hi)) return false;
    return true;
}

SBIR_HD static inline bool dy_strictly_lt(const GpuDyadic& a, const GpuDyadic& b, uint32_t max_l, bool& res) {
    int32_t base = a.m_exp;
    if (a.err_exp < base) base = a.err_exp;
    if (b.m_exp < base) base = b.m_exp;
    if (b.err_exp < base) base = b.err_exp;
    GpuInt a_lo, a_hi, b_lo, b_hi;
    if (!dy_endpoints(a, base, max_l, a_lo, a_hi) || !dy_endpoints(b, base, max_l, b_lo, b_hi)) return false;
    res = (int_cmp(a_hi, b_lo) < 0);
    return true;
}

SBIR_HD static inline bool dy_strictly_pos(const GpuDyadic& a, uint32_t max_l, bool& res) {
    int32_t base = (a.m_exp < a.err_exp) ? a.m_exp : a.err_exp;
    GpuInt lo, hi;
    if (!dy_endpoints(a, base, max_l, lo, hi)) return false;
    res = (lo.neg == 0 && !lo.mag.is_zero());
    return true;
}

// ============================================================================
// Device VM & Step Checker
// ============================================================================

enum VmTag : uint8_t { TAG_INT = 0, TAG_BITS = 1, TAG_DY = 2, TAG_BOOL = 3 };

struct GpuVal {
    VmTag tag;
    bool bval;
    GpuInt ival;
    GpuBitString bsval;
    GpuDyadic dyval;
};

// Two nodes are the same literal: same literal tag and identical content
// (LIT_NAT limbs; LIT_BITSTRING bit_len + words; LIT_DYADIC sign, mantissa,
// exponents and error). Anything else is "not the same literal".
SBIR_HD static inline bool limbs_equal_dev(const uint8_t* buf, const SectionInfo& s_limbs,
                                           uint32_t o1, uint32_t o2, uint32_t n) {
    if (o1 > s_limbs.count || n > s_limbs.count - o1 || o2 > s_limbs.count || n > s_limbs.count - o2) return false;
    for (uint32_t k = 0; k < n; ++k)
        if (rd_u32(buf, s_limbs.offset + (o1 + k) * 4u) != rd_u32(buf, s_limbs.offset + (o2 + k) * 4u)) return false;
    return true;
}

SBIR_HD static inline bool same_literal_device(const uint8_t* buf, const SectionInfo& s_nodes,
                                               const SectionInfo& s_limbs, const SectionInfo& s_bs,
                                               uint32_t x, uint32_t y) {
    if (x >= s_nodes.count || y >= s_nodes.count) return false;
    uint32_t xo = s_nodes.offset + x * 32u, yo = s_nodes.offset + y * 32u;
    uint8_t tag = buf[xo];
    if (tag != buf[yo]) return false;
    uint32_t xa = rd_u32(buf, xo + 4u), ya = rd_u32(buf, yo + 4u);
    if (tag == 8u) { // LIT_NAT: (limb_off, len)
        uint32_t xl = rd_u32(buf, xo + 8u);
        return xl == rd_u32(buf, yo + 8u) && limbs_equal_dev(buf, s_limbs, xa, ya, xl);
    }
    if (tag == 9u) { // LIT_BITSTRING: bitstring index
        if (xa >= s_bs.count || ya >= s_bs.count) return false;
        uint32_t bx = s_bs.offset + xa * 16u, by = s_bs.offset + ya * 16u;
        uint32_t bl = rd_u32(buf, bx);
        if (bl != rd_u32(buf, by)) return false;
        uint32_t words = bl / 32u + ((bl % 32u) ? 1u : 0u);
        return limbs_equal_dev(buf, s_limbs, rd_u32(buf, bx + 4u), rd_u32(buf, by + 4u), words);
    }
    if (tag == 10u) { // LIT_DYADIC: dyadic index
        SectionInfo s_dy = get_sec(buf, SEC_DYADICS);
        if (xa >= s_dy.count || ya >= s_dy.count) return false;
        uint32_t dx = s_dy.offset + xa * 32u, dy = s_dy.offset + ya * 32u;
        uint32_t ml = rd_u32(buf, dx + 8u), el = rd_u32(buf, dx + 20u);
        return buf[dx] == buf[dy] && ml == rd_u32(buf, dy + 8u) && el == rd_u32(buf, dy + 20u)
            && rd_u32(buf, dx + 12u) == rd_u32(buf, dy + 12u) && rd_u32(buf, dx + 24u) == rd_u32(buf, dy + 24u)
            && limbs_equal_dev(buf, s_limbs, rd_u32(buf, dx + 4u), rd_u32(buf, dy + 4u), ml)
            && limbs_equal_dev(buf, s_limbs, rd_u32(buf, dx + 16u), rd_u32(buf, dy + 16u), el);
    }
    return false;
}

SBIR_HD static inline StepVerdict check_e_eval_device(
    const uint8_t* buf, uint32_t max_limbs, uint32_t step_budget,
    uint32_t lhs_id, uint32_t rhs_id, uint32_t engine_id,
    uint32_t pc_start, uint32_t pc_len, uint32_t step_limit
) {
    SectionInfo s_limbs = get_sec(buf, SEC_LIMBS);
    SectionInfo s_bs = get_sec(buf, SEC_BITSTRINGS);
    SectionInfo s_dy = get_sec(buf, SEC_DYADICS);
    SectionInfo s_nodes = get_sec(buf, SEC_NODES);
    SectionInfo s_eng = get_sec(buf, SEC_ENGINE_TABLE);
    SectionInfo s_vm = get_sec(buf, SEC_VM_CODE);

    if (lhs_id >= s_nodes.count || rhs_id >= s_nodes.count) return {VERDICT_REJECT, CODE_BAD_REF};
    uint32_t lhs_lbv = rd_u32(buf, s_nodes.offset + lhs_id * 32 + 16);
    if (lhs_lbv != 0 || step_limit == 0 || step_limit > step_budget) {
        return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
    }
    // Errata 2 (spec §3.5): lhs must be the same literal as rhs. rhs is always
    // a literal here, so structural equality is: same tag and same content.
    if (!same_literal_device(buf, s_nodes, s_limbs, s_bs, lhs_id, rhs_id)) {
        return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
    }

    bool eng_ok = false;
    for (uint32_t i = 0; i < s_eng.count; ++i) {
        uint32_t o = s_eng.offset + i * 16;
        uint32_t eid = rd_u32(buf, o);
        uint32_t exact = rd_u32(buf, o + 4);
        uint32_t max_op = rd_u32(buf, o + 8);
        if (eid == engine_id && eid == 1 && exact == 1 && pc_len <= max_op) {
            eng_ok = true;
            break;
        }
    }
    if (!eng_ok) return {VERDICT_REJECT, CODE_UNKNOWN_RULE};
    if (pc_len == 0 || pc_start > s_vm.count || pc_len > s_vm.count - pc_start) return {VERDICT_REJECT, CODE_VM_BAD_PROG};
    if (pc_len > GPU_MAX_REGS) return {VERDICT_INCONCLUSIVE, CODE_DEVICE_LIMIT};

    GpuVal regs[GPU_MAX_REGS];
    for (uint32_t lpc = 0; lpc < pc_len; ++lpc) {
        if (lpc + 1 > step_limit) return {VERDICT_INCONCLUSIVE, CODE_STEP_BUDGET};
        uint32_t io = s_vm.offset + (pc_start + lpc) * 16;
        uint16_t op = rd_u16(buf, io);
        uint16_t flags = rd_u16(buf, io + 2);
        uint32_t dst = rd_u32(buf, io + 4);
        uint32_t s0 = rd_u32(buf, io + 8);
        uint32_t s1 = rd_u32(buf, io + 12);
        if (flags != 0 || dst != lpc) return {VERDICT_REJECT, CODE_VM_BAD_PROG};

        GpuVal& out = regs[lpc];
        if (op == 1 || op == 2) { // LOAD_NAT / LOAD_NEG_INT
            if (s1 > max_limbs || s1 > GPU_MAX_LIMBS) return {VERDICT_INCONCLUSIVE, CODE_LIMB_OVERFLOW};
            if (s0 > s_limbs.count || s1 > s_limbs.count - s0) return {VERDICT_REJECT, CODE_VM_BAD_PROG};
            if (s1 > 0 && rd_u32(buf, s_limbs.offset + (s0 + s1 - 1) * 4) == 0) return {VERDICT_REJECT, CODE_VM_BAD_PROG};
            out.tag = TAG_INT;
            out.ival.neg = (op == 2) ? 1 : 0;
            out.ival.mag.len = s1;
            for (uint32_t k = 0; k < s1; ++k) out.ival.mag.w[k] = rd_u32(buf, s_limbs.offset + (s0 + k) * 4);
            out.ival.mag.normalize();
            if (op == 2 && out.ival.mag.is_zero()) return {VERDICT_REJECT, CODE_VM_BAD_PROG};
        } else if (op == 3) { // LOAD_BS
            if (s0 >= s_bs.count) return {VERDICT_REJECT, CODE_VM_BAD_PROG};
            uint32_t bo = s_bs.offset + s0 * 16;
            uint32_t blen = rd_u32(buf, bo);
            uint32_t woff = rd_u32(buf, bo + 4);
            uint32_t nwords = (blen + 31u) / 32u;
            if (nwords > GPU_MAX_LIMBS) return {VERDICT_INCONCLUSIVE, CODE_DEVICE_LIMIT};
            if (woff > s_limbs.count || nwords > s_limbs.count - woff) return {VERDICT_REJECT, CODE_VM_BAD_PROG};
            out.tag = TAG_BITS;
            out.bsval.bit_len = blen;
            out.bsval.words = nwords;
            for (uint32_t k = 0; k < nwords; ++k) out.bsval.w[k] = rd_u32(buf, s_limbs.offset + (woff + k) * 4);
            out.bsval.mask_top();
        } else if (op == 4) { // LOAD_DYADIC
            if (s0 >= s_dy.count) return {VERDICT_REJECT, CODE_VM_BAD_PROG};
            uint32_t dyo = s_dy.offset + s0 * 32;
            uint8_t ms = buf[dyo];
            uint32_t moff = rd_u32(buf, dyo + 4);
            uint32_t mlen = rd_u32(buf, dyo + 8);
            int32_t mexp = rd_i32(buf, dyo + 12);
            uint32_t eoff = rd_u32(buf, dyo + 16);
            uint32_t elen = rd_u32(buf, dyo + 20);
            int32_t eexp = rd_i32(buf, dyo + 24);
            if (ms > 1 || (mlen == 0 && ms != 0)) return {VERDICT_REJECT, CODE_VM_BAD_PROG};
            if (mlen > GPU_MAX_LIMBS || elen > GPU_MAX_LIMBS) return {VERDICT_INCONCLUSIVE, CODE_DEVICE_LIMIT};
            if (moff > s_limbs.count || mlen > s_limbs.count - moff) return {VERDICT_REJECT, CODE_VM_BAD_PROG};
            if (eoff > s_limbs.count || elen > s_limbs.count - eoff) return {VERDICT_REJECT, CODE_VM_BAD_PROG};
            if (mlen > 0 && rd_u32(buf, s_limbs.offset + (moff + mlen - 1) * 4) == 0) return {VERDICT_REJECT, CODE_VM_BAD_PROG};
            if (elen > 0 && rd_u32(buf, s_limbs.offset + (eoff + elen - 1) * 4) == 0) return {VERDICT_REJECT, CODE_VM_BAD_PROG};
            out.tag = TAG_DY;
            out.dyval.m.neg = ms;
            out.dyval.m.mag.len = mlen;
            for (uint32_t k = 0; k < mlen; ++k) out.dyval.m.mag.w[k] = rd_u32(buf, s_limbs.offset + (moff + k) * 4);
            out.dyval.m_exp = mexp;
            out.dyval.err.len = elen;
            for (uint32_t k = 0; k < elen; ++k) out.dyval.err.w[k] = rd_u32(buf, s_limbs.offset + (eoff + k) * 4);
            out.dyval.err_exp = eexp;
        } else if (op == 10 || op == 11 || op == 12) { // INT_ADD/SUB/MUL
            if (s0 >= lpc || s1 >= lpc || regs[s0].tag != TAG_INT || regs[s1].tag != TAG_INT)
                return {VERDICT_REJECT, CODE_VM_TYPE_MISMATCH};
            out.tag = TAG_INT;
            bool ok = (op == 10) ? int_add(regs[s0].ival, regs[s1].ival, max_limbs, out.ival)
                    : (op == 11) ? int_sub(regs[s0].ival, regs[s1].ival, max_limbs, out.ival)
                                 : int_mul(regs[s0].ival, regs[s1].ival, max_limbs, out.ival);
            if (!ok) return {VERDICT_INCONCLUSIVE, CODE_LIMB_OVERFLOW};
        } else if (op == 28) { // BV_CLMUL
            if (s0 >= lpc || s1 >= lpc || regs[s0].tag != TAG_BITS || regs[s1].tag != TAG_BITS)
                return {VERDICT_REJECT, CODE_VM_TYPE_MISMATCH};
            out.tag = TAG_BITS;
            if (!bs_clmul(regs[s0].bsval, regs[s1].bsval, out.bsval))
                return {VERDICT_REJECT, CODE_VM_TYPE_MISMATCH};
        } else if (op == 29) { // BV_EQ
            if (s0 >= lpc || s1 >= lpc || regs[s0].tag != TAG_BITS || regs[s1].tag != TAG_BITS)
                return {VERDICT_REJECT, CODE_VM_TYPE_MISMATCH};
            const GpuBitString& a = regs[s0].bsval;
            const GpuBitString& b = regs[s1].bsval;
            if (a.bit_len != b.bit_len) return {VERDICT_REJECT, CODE_VM_TYPE_MISMATCH};
            bool eq = true;
            for (uint32_t k = 0; k < a.words; ++k) if (a.w[k] != b.w[k]) { eq = false; break; }
            out.tag = TAG_BOOL;
            out.bval = eq;
        } else if (op == 30 || op == 31 || op == 32) { // DY_ADD/SUB/MUL
            if (s0 >= lpc || s1 >= lpc || regs[s0].tag != TAG_DY || regs[s1].tag != TAG_DY)
                return {VERDICT_REJECT, CODE_VM_TYPE_MISMATCH};
            out.tag = TAG_DY;
            bool ok = (op == 30) ? dy_add(regs[s0].dyval, regs[s1].dyval, max_limbs, out.dyval)
                    : (op == 31) ? dy_sub(regs[s0].dyval, regs[s1].dyval, max_limbs, out.dyval)
                                 : dy_mul(regs[s0].dyval, regs[s1].dyval, max_limbs, out.dyval);
            if (!ok) return {VERDICT_INCONCLUSIVE, CODE_LIMB_OVERFLOW};
        } else if (op == 33) { // DY_SQR
            if (s0 >= lpc || regs[s0].tag != TAG_DY) return {VERDICT_REJECT, CODE_VM_TYPE_MISMATCH};
            out.tag = TAG_DY;
            if (!dy_mul(regs[s0].dyval, regs[s0].dyval, max_limbs, out.dyval))
                return {VERDICT_INCONCLUSIVE, CODE_LIMB_OVERFLOW};
        } else if (op == 35) { // DY_LT
            if (s0 >= lpc || s1 >= lpc || regs[s0].tag != TAG_DY || regs[s1].tag != TAG_DY)
                return {VERDICT_REJECT, CODE_VM_TYPE_MISMATCH};
            out.tag = TAG_BOOL;
            if (!dy_strictly_lt(regs[s0].dyval, regs[s1].dyval, max_limbs, out.bval))
                return {VERDICT_INCONCLUSIVE, CODE_LIMB_OVERFLOW};
        } else if (op == 37) { // DY_STRICT_POS
            if (s0 >= lpc || regs[s0].tag != TAG_DY) return {VERDICT_REJECT, CODE_VM_TYPE_MISMATCH};
            out.tag = TAG_BOOL;
            if (!dy_strictly_pos(regs[s0].dyval, max_limbs, out.bval))
                return {VERDICT_INCONCLUSIVE, CODE_LIMB_OVERFLOW};
        } else if (op == 41) { // BOOL_AND
            if (s0 >= lpc || s1 >= lpc || regs[s0].tag != TAG_BOOL || regs[s1].tag != TAG_BOOL)
                return {VERDICT_REJECT, CODE_VM_TYPE_MISMATCH};
            out.tag = TAG_BOOL;
            out.bval = regs[s0].bval && regs[s1].bval;
        } else {
            return {VERDICT_INCONCLUSIVE, CODE_DEVICE_LIMIT};
        }
    }

    // Match final register against rhs_node (NODE_LIT_NAT = 8)
    const GpuVal& fin = regs[pc_len - 1];
    uint32_t rno = s_nodes.offset + rhs_id * 32;
    uint8_t rtag = buf[rno];
    if (rtag == 8) {
        uint32_t roff = rd_u32(buf, rno + 4);
        uint32_t rlen = rd_u32(buf, rno + 8);
        if (rlen > GPU_MAX_LIMBS) return {VERDICT_INCONCLUSIVE, CODE_DEVICE_LIMIT};
        // Bounds of the rhs literal's limb slice (an unchecked read here
        // segfaulted the host build on a crafted certificate).
        if (roff > s_limbs.count || rlen > s_limbs.count - roff) return {VERDICT_REJECT, CODE_BAD_REF};
        GpuNat rhs;
        rhs.len = rlen;
        for (uint32_t k = 0; k < rlen; ++k) rhs.w[k] = rd_u32(buf, s_limbs.offset + (roff + k) * 4);
        rhs.normalize();
        if (fin.tag == TAG_BOOL) {
            GpuNat exp;
            if (fin.bval) { exp.len = 1; exp.w[0] = 1; } else { exp.set_zero(); }
            return (nat_cmp(exp, rhs) == 0)
                ? StepVerdict{VERDICT_ACCEPT, CODE_OK}
                : StepVerdict{VERDICT_REJECT, CODE_VM_VALUE_MISMATCH};
        }
        if (fin.tag == TAG_INT) {
            if (fin.ival.neg != 0) return {VERDICT_REJECT, CODE_VM_VALUE_MISMATCH};
            return (nat_cmp(fin.ival.mag, rhs) == 0)
                ? StepVerdict{VERDICT_ACCEPT, CODE_OK}
                : StepVerdict{VERDICT_REJECT, CODE_VM_VALUE_MISMATCH};
        }
    }
    return {VERDICT_REJECT, CODE_VM_VALUE_MISMATCH};
}

SBIR_HD static inline StepVerdict unwind_app_device(
    const uint8_t* buf, const SectionInfo& s_nodes, uint32_t node,
    uint32_t& out_head, uint32_t args[32], uint32_t& out_nargs
) {
    uint32_t rev[32];
    uint32_t cnt = 0;
    uint32_t cur = node;
    while (true) {
        if (cur >= s_nodes.count) return {VERDICT_REJECT, CODE_BAD_REF};
        uint32_t no = s_nodes.offset + cur * 32;
        if (buf[no] == 3) { // NODE_APP
            if (cnt >= 32) return {VERDICT_INCONCLUSIVE, CODE_DEVICE_LIMIT};
            rev[cnt++] = rd_u32(buf, no + 8);
            cur = rd_u32(buf, no + 4);
        } else {
            out_head = cur;
            out_nargs = cnt;
            for (uint32_t i = 0; i < cnt; ++i) args[i] = rev[cnt - 1 - i];
            return {VERDICT_ACCEPT, CODE_OK};
        }
    }
}

SBIR_HD static inline StepVerdict load_nat_node_device(
    const uint8_t* buf, const SectionInfo& s_nodes, const SectionInfo& s_limbs,
    uint32_t max_limbs, uint32_t nid, GpuNat& out
) {
    if (nid >= s_nodes.count) return {VERDICT_REJECT, CODE_BAD_REF};
    uint32_t no = s_nodes.offset + nid * 32;
    if (buf[no] != 8) return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
    uint32_t off = rd_u32(buf, no + 4);
    uint32_t len = rd_u32(buf, no + 8);
    if (len > max_limbs || len > GPU_MAX_LIMBS) return {VERDICT_INCONCLUSIVE, CODE_LIMB_OVERFLOW};
    if (off > s_limbs.count || len > s_limbs.count - off) return {VERDICT_REJECT, CODE_BAD_REF};
    if (len > 0 && rd_u32(buf, s_limbs.offset + (off + len - 1) * 4) == 0) return {VERDICT_REJECT, CODE_BAD_REF};
    out.len = len;
    for (uint32_t k = 0; k < len; ++k) out.w[k] = rd_u32(buf, s_limbs.offset + (off + k) * 4);
    out.normalize();
    return {VERDICT_ACCEPT, CODE_OK};
}


// Errata 1: `node` is Const(d, []) with d the builtin of id `id`. Valid only
// after validate_builtins_device accepted the buffer.
SBIR_HD static inline bool is_builtin_const_device(const uint8_t* buf, const SectionInfo& s_nodes,
                                                   uint32_t node, uint32_t id) {
    if (node >= s_nodes.count) return false;
    uint32_t no = s_nodes.offset + node * 32u;
    if (buf[no] != 2u || rd_u32(buf, no + 12u) != 0u) return false; // NODE_CONST, no levels
    SectionInfo s_deps = get_sec(buf, SEC_DEPS);
    uint32_t d = rd_u32(buf, no + 4u);
    if (d >= s_deps.count) return false;
    uint32_t o = s_deps.offset + d * 64u;
    return (buf[o + 1u] & DEP_FLAG_BUILTIN) != 0u && rd_u32(buf, o + 20u) == id;
}

SBIR_HD static inline StepVerdict check_step_device(const uint8_t* buf, uint32_t idx) {
    uint32_t step_budget = rd_u32(buf, 20);
    uint32_t max_limbs = rd_u32(buf, 24);
    SectionInfo s_steps = get_sec(buf, SEC_STEPS);
    SectionInfo s_nodes = get_sec(buf, SEC_NODES);
    if (idx >= s_steps.count) return {VERDICT_REJECT, CODE_BAD_REF};

    uint32_t so = s_steps.offset + idx * 48;
    uint8_t kind = buf[so];
    uint8_t rule = buf[so + 1];
    uint32_t level = rd_u32(buf, so + 4);
    uint32_t r0 = rd_u32(buf, so + 12);
    uint32_t r1 = rd_u32(buf, so + 16);
    uint32_t r2 = rd_u32(buf, so + 20);
    uint32_t r3 = rd_u32(buf, so + 24);
    uint32_t r4 = rd_u32(buf, so + 28);
    uint32_t r5 = rd_u32(buf, so + 32);

    if (kind == 5 && rule == 1) { // E_EVAL
        return check_e_eval_device(buf, max_limbs, step_budget, r0, r1, r2, r3, r4, r5);
    }
    if (kind == 3 && rule == 11) { // C_EVAL
        if (r2 >= idx) return {VERDICT_REJECT, CODE_STRATUM_ORDER};
        uint32_t po = s_steps.offset + r2 * 48;
        if (rd_u32(buf, po + 4) >= level || buf[po] != 5) return {VERDICT_REJECT, CODE_STRATUM_ORDER};
        if (rd_u32(buf, po + 12) != r0 || rd_u32(buf, po + 16) != r1) return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
        return {VERDICT_ACCEPT, CODE_OK};
    }
    if (kind == 3 && rule == 1) { // C_REFL
        return (r0 == r1 && r0 < s_nodes.count)
            ? StepVerdict{VERDICT_ACCEPT, CODE_OK}
            : StepVerdict{VERDICT_REJECT, CODE_PREMISE_MISMATCH};
    }
    // Rules below are checked here only for index bounds and stratum order,
    // NOT for their typing/substitution/reduction content. A bounds-only check
    // must never yield ACCEPT, so a structurally fine step of these rules is
    // INCONCLUSIVE (CODE_NOT_CHECKED): only the Rust and C99 checkers decide them.
    if (kind == 4 && (rule == 1 || rule == 2)) { // S_INST, S_LEVEL_INST
        if (r0 >= s_nodes.count) return {VERDICT_REJECT, CODE_BAD_REF};
        if (rule == 1 && (r1 >= s_nodes.count || r2 >= s_nodes.count)) return {VERDICT_REJECT, CODE_BAD_REF};
        if (rule == 2 && r3 >= s_nodes.count) return {VERDICT_REJECT, CODE_BAD_REF};
        return {VERDICT_INCONCLUSIVE, CODE_NOT_CHECKED};
    }
    if (kind == 1 && (rule == 1 || rule == 2 || rule == 3 || rule == 4 || rule == 5 || rule == 6)) {
        // Core typing rules (T_SORT, T_BVAR, T_CONST, T_APP, T_LAM, T_PI): structural bounds + stratum order
        if (r0 >= s_nodes.count || r1 >= s_nodes.count) return {VERDICT_REJECT, CODE_BAD_REF};
        if (rule == 4) {
            if (r2 >= idx || r3 >= idx || r4 >= idx) return {VERDICT_REJECT, CODE_STRATUM_ORDER};
            if (rd_u32(buf, s_steps.offset + r2 * 48 + 4) >= level
                || rd_u32(buf, s_steps.offset + r3 * 48 + 4) >= level
                || rd_u32(buf, s_steps.offset + r4 * 48 + 4) >= level)
                return {VERDICT_REJECT, CODE_STRATUM_ORDER};
        }
        if (rule == 5 || rule == 6) {
            if (r2 >= idx || r3 >= idx) return {VERDICT_REJECT, CODE_STRATUM_ORDER};
            uint32_t p2 = s_steps.offset + r2 * 48;
            uint32_t p3 = s_steps.offset + r3 * 48;
            if (rd_u32(buf, p2 + 4) >= level || rd_u32(buf, p3 + 4) >= level)
                return {VERDICT_REJECT, CODE_STRATUM_ORDER};
        }
        return {VERDICT_INCONCLUSIVE, CODE_NOT_CHECKED};
    }
    if (kind == 1 && rule == 10) { // T_PROJ_PROOF
        SectionInfo s_deps = get_sec(buf, SEC_DEPS);
        SectionInfo s_lists = get_sec(buf, SEC_LISTS);
        SectionInfo s_levels = get_sec(buf, SEC_LEVELS);
        if (r0 >= s_nodes.count || r1 >= s_nodes.count) return {VERDICT_REJECT, CODE_BAD_REF};
        uint32_t tno = s_nodes.offset + r0 * 32;
        if (buf[tno] != 7) return {VERDICT_REJECT, CODE_PREMISE_MISMATCH}; // NODE_PROJ
        uint32_t ind_id = rd_u32(buf, tno + 4);
        uint32_t field_idx = rd_u32(buf, tno + 8);
        if (ind_id >= s_deps.count) return {VERDICT_REJECT, CODE_BAD_REF};
        uint32_t io = s_deps.offset + ind_id * 64;
        if (buf[io] != 3 || rd_u32(buf, io + 28) != 1 || (buf[io + 1] & 1u) == 0u)
            return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
        uint32_t spec_off = rd_u32(buf, io + 12);
        if (spec_off >= s_lists.count) return {VERDICT_REJECT, CODE_BAD_REF};
        uint32_t ctor_id = rd_u32(buf, s_lists.offset + spec_off * 4);
        if (ctor_id >= s_deps.count) return {VERDICT_REJECT, CODE_BAD_REF};
        if (field_idx >= rd_u32(buf, s_deps.offset + ctor_id * 64 + 28))
            return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
        if (r2 >= idx || r3 >= idx) return {VERDICT_REJECT, CODE_STRATUM_ORDER};
        uint32_t p2 = s_steps.offset + r2 * 48;
        uint32_t p3 = s_steps.offset + r3 * 48;
        if (rd_u32(buf, p2 + 4) >= level || buf[p2] != 1 || rd_u32(buf, p3 + 4) >= level || buf[p3] != 1)
            return {VERDICT_REJECT, CODE_STRATUM_ORDER};
        uint32_t fp_ty = rd_u32(buf, p3 + 16);
        if (fp_ty >= s_nodes.count) return {VERDICT_REJECT, CODE_BAD_REF};
        uint32_t fpso = s_nodes.offset + fp_ty * 32;
        if (buf[fpso] != 0) return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
        uint32_t lv_id = rd_u32(buf, fpso + 4);
        if (lv_id >= s_levels.count || buf[s_levels.offset + lv_id * 16] != 0)
            return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
        // Shape only: the projected type r1 is not compared with the field type.
        return {VERDICT_INCONCLUSIVE, CODE_NOT_CHECKED};
    }
    if (kind == 2 && rule == 6) { // W_IOTA_IDX
        SectionInfo s_deps = get_sec(buf, SEC_DEPS);
        SectionInfo s_lists = get_sec(buf, SEC_LISTS);
        uint32_t rec_head = 0, sp_n = 0, sp_args[32];
        StepVerdict uv = unwind_app_device(buf, s_nodes, r0, rec_head, sp_args, sp_n);
        if (uv.status != VERDICT_ACCEPT) return uv;
        uint32_t rno = s_nodes.offset + rec_head * 32;
        if (buf[rno] != 2) return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
        uint32_t rec_id = rd_u32(buf, rno + 4);
        if (rec_id >= s_deps.count) return {VERDICT_REJECT, CODE_BAD_REF};
        uint32_t ro = s_deps.offset + rec_id * 64;
        if (buf[ro] != 5) return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
        uint32_t np = rd_u32(buf, ro + 24);
        uint32_t ni = rd_u32(buf, ro + 28);
        uint32_t spec_off = rd_u32(buf, ro + 12);
        if (ni == 0 || spec_off + 1 >= s_lists.count) return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
        uint32_t num_minors = rd_u32(buf, s_lists.offset + spec_off * 4);
        uint32_t num_motives = rd_u32(buf, s_lists.offset + (spec_off + 1) * 4);
        uint32_t exp_sp = np + num_motives + num_minors + ni + 1;
        if (sp_n != exp_sp) return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
        uint32_t maj_head = 0, maj_n = 0, maj_args[32];
        uv = unwind_app_device(buf, s_nodes, sp_args[exp_sp - 1], maj_head, maj_args, maj_n);
        if (uv.status != VERDICT_ACCEPT) return uv;
        uint32_t mno = s_nodes.offset + maj_head * 32;
        if (buf[mno] != 2 || rd_u32(buf, mno + 4) != r3 || r3 >= s_deps.count)
            return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
        uint32_t co = s_deps.offset + r3 * 64;
        if (buf[co] != 4 || rd_u32(buf, co + 20) != rd_u32(buf, ro + 20)
            || rd_u32(buf, co + 24) != r2 || maj_n != np + rd_u32(buf, co + 28))
            return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
        uint32_t r7 = rd_u32(buf, so + 40);
        if (r7 != NONE_U32) {
            if (r7 >= idx || rd_u32(buf, s_steps.offset + r7 * 48 + 4) >= level)
                return {VERDICT_REJECT, CODE_STRATUM_ORDER};
        }
        // Shape only: the claimed reduct r1 is never compared with the rule's RHS.
        return {VERDICT_INCONCLUSIVE, CODE_NOT_CHECKED};
    }
    if (kind == 2 && rule == 8) { // W_NAT_OP
        SectionInfo s_limbs = get_sec(buf, SEC_LIMBS);
        uint32_t head = 0, nargs = 0, args[32];
        StepVerdict uv = unwind_app_device(buf, s_nodes, r0, head, args, nargs);
        if (uv.status != VERDICT_ACCEPT) return uv;
        // Errata 1: the applied function must be the builtin for op r2.
        if (r2 < 1u || r2 > 15u) return {VERDICT_REJECT, CODE_UNKNOWN_RULE};
        if (!is_builtin_const_device(buf, s_nodes, head, BUILTIN_NAT_OP_BASE + r2))
            return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
        GpuNat expected;
        uv = load_nat_node_device(buf, s_nodes, s_limbs, max_limbs, r1, expected);
        if (uv.status != VERDICT_ACCEPT) return uv;
        if (r2 == 10u) { // LOG2
            if (nargs != 1u) return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
            GpuNat a, res;
            uv = load_nat_node_device(buf, s_nodes, s_limbs, max_limbs, args[0], a);
            if (uv.status != VERDICT_ACCEPT) return uv;
            uint32_t bl = a.bit_len();
            res.set_zero();
            if (bl > 1u) { res.len = 1u; res.w[0] = bl - 1u; }
            return (nat_cmp(res, expected) == 0) ? StepVerdict{VERDICT_ACCEPT, CODE_OK}
                                                 : StepVerdict{VERDICT_REJECT, CODE_PREMISE_MISMATCH};
        }
        if (nargs != 2u) return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
        GpuNat a, b, computed;
        uv = load_nat_node_device(buf, s_nodes, s_limbs, max_limbs, args[0], a);
        if (uv.status != VERDICT_ACCEPT) return uv;
        uv = load_nat_node_device(buf, s_nodes, s_limbs, max_limbs, args[1], b);
        if (uv.status != VERDICT_ACCEPT) return uv;
        computed.set_zero();
        bool ok = true;
        if (r2 == 1u) ok = nat_add(a, b, max_limbs, computed);
        else if (r2 == 2u) nat_sub_trunc(a, b, computed);
        else if (r2 == 3u) ok = nat_mul(a, b, max_limbs, computed);
        else if (r2 == 4u) { GpuNat rem; ok = nat_div_rem(a, b, max_limbs, computed, rem); }
        else if (r2 == 5u) { GpuNat q; ok = nat_div_rem(a, b, max_limbs, q, computed); }
        else if (r2 == 6u) ok = nat_gcd(a, b, max_limbs, computed);
        else if (r2 == 7u) { if (nat_cmp(a, b) == 0) { computed.len = 1u; computed.w[0] = 1u; } }
        else if (r2 == 8u) { if (nat_cmp(a, b) <= 0) { computed.len = 1u; computed.w[0] = 1u; } }
        else if (r2 == 9u) { ok = (b.len <= 1u) && nat_pow_u32(a, (b.len == 1u) ? b.w[0] : 0u, max_limbs, computed); }
        else if (r2 == 11u || r2 == 12u || r2 == 13u) {
            uint32_t n = (a.len > b.len) ? a.len : b.len;
            computed.len = n;
            for (uint32_t k = 0; k < n; ++k) {
                uint32_t av = (k < a.len) ? a.w[k] : 0u;
                uint32_t bv = (k < b.len) ? b.w[k] : 0u;
                computed.w[k] = (r2 == 11u) ? (av & bv) : (r2 == 12u) ? (av | bv) : (av ^ bv);
            }
            computed.normalize();
        } else if (r2 == 14u) {
            ok = (b.len <= 1u) && nat_shl(a, (b.len == 1u) ? b.w[0] : 0u, max_limbs, computed);
        } else if (r2 == 15u) {
            uint32_t s = (b.len == 0u) ? 0u : (b.len == 1u) ? b.w[0] : 0xFFFFFFFFu;
            nat_shr(a, s, computed);
        } else {
            return {VERDICT_REJECT, CODE_UNKNOWN_RULE};
        }
        if (!ok) return {VERDICT_INCONCLUSIVE, CODE_LIMB_OVERFLOW};
        return (nat_cmp(computed, expected) == 0) ? StepVerdict{VERDICT_ACCEPT, CODE_OK}
                                                  : StepVerdict{VERDICT_REJECT, CODE_PREMISE_MISMATCH};
    }
    if (kind == 6 && rule == 1) { // D_DECL
        if (r1 >= idx) return {VERDICT_REJECT, CODE_STRATUM_ORDER};
        uint32_t p1 = s_steps.offset + r1 * 48;
        if (rd_u32(buf, p1 + 4) >= level || buf[p1] != 1) return {VERDICT_REJECT, CODE_STRATUM_ORDER};
        if (r2 != NONE_U32) {
            if (r2 >= idx) return {VERDICT_REJECT, CODE_STRATUM_ORDER};
            uint32_t p2 = s_steps.offset + r2 * 48;
            if (rd_u32(buf, p2 + 4) >= level || buf[p2] != 1) return {VERDICT_REJECT, CODE_STRATUM_ORDER};
        }
        // Premise order only: the declaration itself is not checked.
        return {VERDICT_INCONCLUSIVE, CODE_NOT_CHECKED};
    }
    return {VERDICT_INCONCLUSIVE, CODE_DEVICE_LIMIT};
}

// ============================================================================
// Pure-integer SHA-256 & Full Buffer Validation (Zero-Segfault Guarantee)
// ============================================================================

struct GpuSha256 {
    uint32_t state[8];
    uint64_t total_len;
    uint8_t  buf[64];
    uint32_t buf_len;

    SBIR_HD static inline uint32_t rotr(uint32_t x, uint32_t n) {
        return (x >> n) | (x << (32u - n));
    }

    SBIR_HD void compress(const uint8_t blk[64]) {
        static constexpr uint32_t K[64] = {
            0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
            0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
            0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
            0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
            0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
            0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
            0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
            0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
            0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
            0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
            0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
            0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
            0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
            0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
            0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
            0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
        };
        uint32_t w[64];
        for (uint32_t i = 0; i < 16u; ++i) {
            uint32_t o = i * 4u;
            w[i] = (static_cast<uint32_t>(blk[o]) << 24)
                 | (static_cast<uint32_t>(blk[o + 1]) << 16)
                 | (static_cast<uint32_t>(blk[o + 2]) << 8)
                 |  static_cast<uint32_t>(blk[o + 3]);
        }
        for (uint32_t i = 16u; i < 64u; ++i) {
            uint32_t s0 = rotr(w[i - 15], 7u) ^ rotr(w[i - 15], 18u) ^ (w[i - 15] >> 3);
            uint32_t s1 = rotr(w[i - 2], 17u) ^ rotr(w[i - 2], 19u) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
        uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
        for (uint32_t i = 0; i < 64u; ++i) {
            uint32_t S1 = rotr(e, 6u) ^ rotr(e, 11u) ^ rotr(e, 25u);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = h + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr(a, 2u) ^ rotr(a, 13u) ^ rotr(a, 22u);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + maj;
            h = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }
        state[0] += a; state[1] += b; state[2] += c; state[3] += d;
        state[4] += e; state[5] += f; state[6] += g; state[7] += h;
    }

    SBIR_HD void init() {
        state[0] = 0x6a09e667u; state[1] = 0xbb67ae85u;
        state[2] = 0x3c6ef372u; state[3] = 0xa54ff53au;
        state[4] = 0x510e527fu; state[5] = 0x9b05688cu;
        state[6] = 0x1f83d9abu; state[7] = 0x5be0cd19u;
        total_len = 0;
        buf_len = 0;
    }

    SBIR_HD void update(const uint8_t* data, size_t len) {
        size_t i = 0;
        total_len += static_cast<uint64_t>(len);
        if (buf_len > 0) {
            size_t need = 64u - buf_len;
            size_t take = (len < need) ? len : need;
            for (size_t k = 0; k < take; ++k) buf[buf_len + k] = data[k];
            buf_len += static_cast<uint32_t>(take);
            i += take;
            if (buf_len == 64u) { compress(buf); buf_len = 0; }
        }
        while (i + 64u <= len) { compress(data + i); i += 64u; }
        while (i < len) { buf[buf_len++] = data[i++]; }
    }

    SBIR_HD void u8(uint8_t v) {
        total_len += 1;
        buf[buf_len++] = v;
        if (buf_len == 64u) { compress(buf); buf_len = 0; }
    }

    SBIR_HD void u32_le(uint32_t v) {
        u8(static_cast<uint8_t>(v & 0xFFu));
        u8(static_cast<uint8_t>((v >> 8) & 0xFFu));
        u8(static_cast<uint8_t>((v >> 16) & 0xFFu));
        u8(static_cast<uint8_t>((v >> 24) & 0xFFu));
    }

    SBIR_HD void u64_le(uint64_t v) {
        u32_le(static_cast<uint32_t>(v & 0xFFFFFFFFu));
        u32_le(static_cast<uint32_t>(v >> 32));
    }

    SBIR_HD void final(uint8_t out[32]) {
        uint64_t bl = total_len * 8ULL;
        u8(0x80u);
        if (buf_len > 56u) {
            while (buf_len < 64u) buf[buf_len++] = 0;
            compress(buf);
            buf_len = 0;
        }
        while (buf_len < 56u) buf[buf_len++] = 0;
        for (uint32_t k = 0; k < 8u; ++k) {
            buf[56u + k] = static_cast<uint8_t>((bl >> ((7u - k) * 8u)) & 0xFFu);
        }
        compress(buf);
        for (uint32_t i = 0; i < 8u; ++i) {
            out[i * 4u + 0] = static_cast<uint8_t>((state[i] >> 24) & 0xFFu);
            out[i * 4u + 1] = static_cast<uint8_t>((state[i] >> 16) & 0xFFu);
            out[i * 4u + 2] = static_cast<uint8_t>((state[i] >> 8) & 0xFFu);
            out[i * 4u + 3] = static_cast<uint8_t>(state[i] & 0xFFu);
        }
    }
};

// ----------------------------------------------------------------------------
// Record-level validation, ported from sbir-format/src/view.rs
// (validate_internals). Runs after the section/Merkle checks, so every section
// lies inside the buffer. Every record may refer only to earlier records of its
// own section (DAG order), so each loop can trust the stored depth / lbv of the
// records it points to: those were validated in an earlier iteration. No
// recursion and no allocation, so it runs unchanged on the device.
// ----------------------------------------------------------------------------
SBIR_HD static inline bool limb_slice_ok(const uint8_t* buf, const SectionInfo& s_limbs,
                                         uint32_t max_l, uint32_t off, uint32_t ln) {
    if (ln > max_l || off > s_limbs.count || ln > s_limbs.count - off) return false;
    return ln == 0u || rd_u32(buf, s_limbs.offset + (off + ln - 1u) * 4u) != 0u;
}

SBIR_HD static inline bool list_slice_ok(const SectionInfo& s_lists, uint32_t off, uint32_t ln) {
    return off <= s_lists.count && ln <= s_lists.count - off;
}

SBIR_HD static inline void hash_level_ref(GpuSha256& h, const uint8_t* buf, const SectionInfo& s_lv, uint32_t lid) {
    uint32_t o = s_lv.offset + lid * 16u;
    h.u8(buf[o]);
    h.u32_le(rd_u32(buf, o + 4u));
    h.u32_le(rd_u32(buf, o + 8u));
}

SBIR_HD static inline void hash_node_ref(GpuSha256& h, const uint8_t* buf, const SectionInfo& s_nd, uint32_t nid) {
    uint32_t o = s_nd.offset + nid * 32u;
    h.u8(buf[o]);
    h.u32_le(rd_u32(buf, o + 20u));
    h.u32_le(rd_u32(buf, o + 24u));
}

SBIR_HD static inline void hash_limbs(GpuSha256& h, const uint8_t* buf, const SectionInfo& s_limbs,
                                      uint32_t off, uint32_t ln) {
    for (uint32_t k = 0; k < ln; ++k) h.u32_le(rd_u32(buf, s_limbs.offset + (off + k) * 4u));
}

SBIR_HD static inline StepVerdict validate_records(const uint8_t* buf) {
    const StepVerdict BAD = {VERDICT_REJECT, CODE_BAD_REF};
    uint32_t max_l = rd_u32(buf, 24u);
    uint32_t lv_b = rd_u32(buf, 28u);
    uint32_t ctx_d = rd_u32(buf, 32u);
    SectionInfo s_lv = get_sec(buf, SEC_LEVELS);
    SectionInfo s_li = get_sec(buf, SEC_LISTS);
    SectionInfo s_lb = get_sec(buf, SEC_LIMBS);
    SectionInfo s_bs = get_sec(buf, SEC_BITSTRINGS);
    SectionInfo s_dy = get_sec(buf, SEC_DYADICS);
    SectionInfo s_nd = get_sec(buf, SEC_NODES);
    SectionInfo s_dp = get_sec(buf, SEC_DEPS);
    SectionInfo s_vm = get_sec(buf, SEC_VM_CODE);
    SectionInfo s_cx = get_sec(buf, SEC_CONTEXTS);
    SectionInfo s_st = get_sec(buf, SEC_STEPS);

    // 1. Levels
    for (uint32_t i = 0; i < s_lv.count; ++i) {
        uint32_t o = s_lv.offset + i * 16u;
        if (buf[o + 1u] != 0u || buf[o + 2u] != 0u || buf[o + 3u] != 0u) return BAD;
        uint8_t tag = buf[o];
        uint32_t a = rd_u32(buf, o + 4u), b = rd_u32(buf, o + 8u), depth = rd_u32(buf, o + 12u);
        uint32_t exp;
        if (tag == 0u) { if (a != 0u || b != 0u) return BAD; exp = 0u; }
        else if (tag == 4u) { if (b != 0u) return BAD; exp = 0u; }
        else if (tag == 1u) {
            if (a >= i || b != 0u) return BAD;
            exp = rd_u32(buf, s_lv.offset + a * 16u + 12u) + 1u;
        } else if (tag == 2u || tag == 3u) {
            if (a >= i || b >= i) return BAD;
            uint32_t da = rd_u32(buf, s_lv.offset + a * 16u + 12u);
            uint32_t db = rd_u32(buf, s_lv.offset + b * 16u + 12u);
            exp = ((da > db) ? da : db) + 1u;
        } else {
            return BAD;
        }
        if (depth != exp || exp > lv_b) return BAD;
    }

    // 2. Bit strings
    for (uint32_t i = 0; i < s_bs.count; ++i) {
        uint32_t o = s_bs.offset + i * 16u;
        uint32_t bit_len = rd_u32(buf, o), woff = rd_u32(buf, o + 4u);
        if (rd_u32(buf, o + 8u) != 0u || rd_u32(buf, o + 12u) != 0u) return BAD;
        uint32_t words = bit_len / 32u + ((bit_len % 32u) ? 1u : 0u);
        if (words > max_l || woff > s_lb.count || words > s_lb.count - woff) return BAD;
        uint32_t rem = bit_len % 32u;
        if (rem != 0u && words > 0u) {
            uint32_t last = rd_u32(buf, s_lb.offset + (woff + words - 1u) * 4u);
            if ((last >> rem) != 0u) return BAD;
        }
    }

    // 3. Dyadics
    for (uint32_t i = 0; i < s_dy.count; ++i) {
        uint32_t o = s_dy.offset + i * 32u;
        if (buf[o + 1u] != 0u || rd_u16(buf, o + 2u) != 0u || rd_u32(buf, o + 28u) != 0u) return BAD;
        uint8_t ms = buf[o];
        uint32_t mlen = rd_u32(buf, o + 8u);
        if (ms > 1u || (mlen == 0u && ms != 0u)) return BAD;
        if (!limb_slice_ok(buf, s_lb, max_l, rd_u32(buf, o + 4u), mlen)) return BAD;
        if (!limb_slice_ok(buf, s_lb, max_l, rd_u32(buf, o + 16u), rd_u32(buf, o + 20u))) return BAD;
    }

    // 4. Nodes: references, loose-bvar count, structural hash
    GpuSha256 h;
    for (uint32_t i = 0; i < s_nd.count; ++i) {
        uint32_t o = s_nd.offset + i * 32u;
        if (rd_u16(buf, o + 2u) != 0u || rd_u32(buf, o + 28u) != 0u) return BAD;
        uint8_t tag = buf[o];
        uint32_t a = rd_u32(buf, o + 4u), b = rd_u32(buf, o + 8u), c = rd_u32(buf, o + 12u);
        uint32_t lbv = rd_u32(buf, o + 16u);
        h.init();
        h.u8(0x03u);
        h.u8(tag);
        uint32_t exp = 0u;
        if (tag == 0u) { // SORT
            if (a >= s_lv.count || b != 0u || c != 0u) return BAD;
            hash_level_ref(h, buf, s_lv, a);
        } else if (tag == 1u) { // BVAR
            if (b != 0u || c != 0u || a == 0xFFFFFFFFu) return BAD;
            exp = a + 1u;
            h.u32_le(a);
        } else if (tag == 2u) { // CONST
            if (a >= s_dp.count || !list_slice_ok(s_li, b, c)) return BAD;
            h.u32_le(a);
            h.u32_le(c);
            for (uint32_t k = 0; k < c; ++k) {
                uint32_t lid = rd_u32(buf, s_li.offset + (b + k) * 4u);
                if (lid >= s_lv.count) return BAD;
                hash_level_ref(h, buf, s_lv, lid);
            }
        } else if (tag == 3u || tag == 4u || tag == 5u) { // APP, LAM, PI
            if (a >= i || b >= i || c != 0u) return BAD;
            uint32_t la = rd_u32(buf, s_nd.offset + a * 32u + 16u);
            uint32_t lb2 = rd_u32(buf, s_nd.offset + b * 32u + 16u);
            if (tag != 3u) lb2 = (lb2 > 0u) ? lb2 - 1u : 0u;
            exp = (la > lb2) ? la : lb2;
            hash_node_ref(h, buf, s_nd, a);
            hash_node_ref(h, buf, s_nd, b);
        } else if (tag == 6u) { // LET
            if (a >= i || b >= i || c >= i) return BAD;
            uint32_t la = rd_u32(buf, s_nd.offset + a * 32u + 16u);
            uint32_t lb2 = rd_u32(buf, s_nd.offset + b * 32u + 16u);
            uint32_t lc = rd_u32(buf, s_nd.offset + c * 32u + 16u);
            lc = (lc > 0u) ? lc - 1u : 0u;
            exp = (la > lb2) ? la : lb2;
            if (lc > exp) exp = lc;
            hash_node_ref(h, buf, s_nd, a);
            hash_node_ref(h, buf, s_nd, b);
            hash_node_ref(h, buf, s_nd, c);
        } else if (tag == 7u) { // PROJ
            if (a >= s_dp.count || c >= i) return BAD;
            exp = rd_u32(buf, s_nd.offset + c * 32u + 16u);
            h.u32_le(a);
            h.u32_le(b);
            hash_node_ref(h, buf, s_nd, c);
        } else if (tag == 8u) { // LIT_NAT
            if (c != 0u || !limb_slice_ok(buf, s_lb, max_l, a, b)) return BAD;
            h.u32_le(b);
            hash_limbs(h, buf, s_lb, a, b);
        } else if (tag == 9u) { // LIT_BITSTRING
            if (a >= s_bs.count || b != 0u || c != 0u) return BAD;
            uint32_t bo = s_bs.offset + a * 16u;
            uint32_t bit_len = rd_u32(buf, bo), woff = rd_u32(buf, bo + 4u);
            uint32_t words = bit_len / 32u + ((bit_len % 32u) ? 1u : 0u);
            h.u32_le(bit_len);
            hash_limbs(h, buf, s_lb, woff, words);
        } else if (tag == 10u) { // LIT_DYADIC
            if (a >= s_dy.count || b != 0u || c != 0u) return BAD;
            uint32_t q = s_dy.offset + a * 32u;
            uint32_t mlen = rd_u32(buf, q + 8u), elen = rd_u32(buf, q + 20u);
            h.u8(buf[q]);
            h.u32_le(mlen);
            hash_limbs(h, buf, s_lb, rd_u32(buf, q + 4u), mlen);
            h.u32_le(rd_u32(buf, q + 12u));
            h.u32_le(elen);
            hash_limbs(h, buf, s_lb, rd_u32(buf, q + 16u), elen);
            h.u32_le(rd_u32(buf, q + 24u));
        } else {
            return BAD;
        }
        if (lbv != exp) return BAD;
        uint8_t d[32];
        h.final(d);
        for (uint32_t k = 0; k < 8u; ++k) if (d[k] != buf[o + 20u + k]) return BAD;
    }

    // 5. Dependencies: kind, flags, closed type/value, statement digest
    for (uint32_t i = 0; i < s_dp.count; ++i) {
        uint32_t o = s_dp.offset + i * 64u;
        uint8_t kind = buf[o], dflags = buf[o + 1u];
        uint16_t nup = rd_u16(buf, o + 2u);
        uint32_t ty = rd_u32(buf, o + 4u), val = rd_u32(buf, o + 8u);
        uint32_t soff = rd_u32(buf, o + 12u), slen = rd_u32(buf, o + 16u);
        if (kind > 7u || (dflags & ~0x3Fu) != 0u || ty >= s_nd.count) return BAD;
        if (rd_u32(buf, s_nd.offset + ty * 32u + 16u) != 0u) return BAD;
        if (val != NONE_U32 && (val >= s_nd.count || rd_u32(buf, s_nd.offset + val * 32u + 16u) != 0u)) return BAD;
        if (!list_slice_ok(s_li, soff, slen)) return BAD;
        h.init();
        h.u8(0x02u);
        h.u8(kind);
        h.u8(static_cast<uint8_t>(dflags & ~0x04u));
        h.u8(static_cast<uint8_t>(nup & 0xFFu));
        h.u8(static_cast<uint8_t>(nup >> 8));
        hash_node_ref(h, buf, s_nd, ty);
        if (val != NONE_U32) { h.u8(1u); hash_node_ref(h, buf, s_nd, val); } else { h.u8(0u); }
        h.u32_le(rd_u32(buf, o + 20u));
        h.u32_le(rd_u32(buf, o + 24u));
        h.u32_le(rd_u32(buf, o + 28u));
        h.u32_le(slen);
        for (uint32_t k = 0; k < slen; ++k) h.u32_le(rd_u32(buf, s_li.offset + (soff + k) * 4u));
        uint8_t d[32];
        h.final(d);
        for (uint32_t k = 0; k < 32u; ++k) if (d[k] != buf[o + 32u + k]) return BAD;
    }

    // 7. VM code: flags zero
    for (uint32_t i = 0; i < s_vm.count; ++i) {
        if (rd_u16(buf, s_vm.offset + i * 16u + 2u) != 0u) return BAD;
    }

    // 8. Contexts: parent chain over earlier ids, depth within budget
    for (uint32_t i = 0; i < s_cx.count; ++i) {
        uint32_t o = s_cx.offset + i * 16u;
        uint32_t parent = rd_u32(buf, o), cty = rd_u32(buf, o + 4u);
        uint32_t cval = rd_u32(buf, o + 8u), cdepth = rd_u32(buf, o + 12u);
        if (cty >= s_nd.count || (cval != NONE_U32 && cval >= s_nd.count)) return BAD;
        uint32_t exp;
        if (parent == NONE_U32) {
            exp = 1u;
        } else {
            if (parent >= i) return BAD;
            exp = rd_u32(buf, s_cx.offset + parent * 16u + 12u) + 1u;
        }
        if (cdepth != exp || exp > ctx_d) return BAD;
    }

    // 9. Steps: reserved word zero, context id in range
    for (uint32_t i = 0; i < s_st.count; ++i) {
        uint32_t o = s_st.offset + i * 48u;
        if (rd_u32(buf, o + 44u) != 0u) return BAD;
        uint32_t ctx_id = rd_u32(buf, o + 8u);
        if (ctx_id != NONE_U32 && ctx_id >= s_cx.count) return BAD;
    }
    return {VERDICT_ACCEPT, CODE_OK};
}

// Errata 1 (spec §2a): every DEP_FLAG_BUILTIN dependency must be a bodyless,
// parameter-free axiom with a known, unique id and the exact required type.
SBIR_HD static inline bool node_is_type1_dev(const uint8_t* buf, const SectionInfo& s_nd,
                                             const SectionInfo& s_lv, uint32_t n) {
    if (n >= s_nd.count) return false;
    uint32_t o = s_nd.offset + n * 32u;
    if (buf[o] != 0u) return false;                          // NODE_SORT
    uint32_t l = rd_u32(buf, o + 4u);
    if (l >= s_lv.count || buf[s_lv.offset + l * 16u] != 1u) return false;  // LVL_SUCC
    uint32_t z = rd_u32(buf, s_lv.offset + l * 16u + 4u);
    return z < s_lv.count && buf[s_lv.offset + z * 16u] == 0u;            // LVL_ZERO
}

SBIR_HD static inline bool node_is_nat_dev(const uint8_t* buf, const SectionInfo& s_nd,
                                           uint32_t n, uint32_t nat) {
    if (nat == NONE_U32 || n >= s_nd.count) return false;
    uint32_t o = s_nd.offset + n * 32u;
    return buf[o] == 2u && rd_u32(buf, o + 4u) == nat && rd_u32(buf, o + 12u) == 0u;
}

SBIR_HD static inline bool node_pi_dev(const uint8_t* buf, const SectionInfo& s_nd,
                                       uint32_t n, uint32_t& dom, uint32_t& cod) {
    if (n >= s_nd.count) return false;
    uint32_t o = s_nd.offset + n * 32u;
    if (buf[o] != 5u) return false;                          // NODE_PI
    dom = rd_u32(buf, o + 4u);
    cod = rd_u32(buf, o + 8u);
    return true;
}

SBIR_HD static inline StepVerdict validate_builtins_device(const uint8_t* buf) {
    const StepVerdict BAD = {VERDICT_REJECT, CODE_BAD_BUILTIN};
    SectionInfo s_dp = get_sec(buf, SEC_DEPS);
    SectionInfo s_nd = get_sec(buf, SEC_NODES);
    SectionInfo s_lv = get_sec(buf, SEC_LEVELS);
    uint32_t seen = 0u, nat = NONE_U32;
    for (uint32_t i = 0; i < s_dp.count; ++i) {
        uint32_t o = s_dp.offset + i * 64u;
        uint8_t fl = buf[o + 1u];
        if ((fl & DEP_FLAG_BUILTIN) == 0u) continue;
        uint32_t id = rd_u32(buf, o + 20u);
        bool valid_id = id == BUILTIN_NAT || id == BUILTIN_BITSTRING || id == BUILTIN_DYADIC
            || (id >= BUILTIN_NAT_OP_BASE + 1u && id <= BUILTIN_NAT_OP_BASE + 15u);
        if (fl != DEP_FLAG_BUILTIN || buf[o] != 0u /* DEP_AXIOM */ || rd_u32(buf, o + 8u) != NONE_U32
            || rd_u16(buf, o + 2u) != 0u || rd_u32(buf, o + 16u) != 0u
            || rd_u32(buf, o + 24u) != 0u || rd_u32(buf, o + 28u) != 0u || !valid_id
            || ((seen >> id) & 1u) != 0u)
            return BAD;
        seen |= (1u << id);
        if (id == BUILTIN_NAT) nat = i;
    }
    for (uint32_t i = 0; i < s_dp.count; ++i) {
        uint32_t o = s_dp.offset + i * 64u;
        if ((buf[o + 1u] & DEP_FLAG_BUILTIN) == 0u) continue;
        uint32_t id = rd_u32(buf, o + 20u), ty = rd_u32(buf, o + 4u), a = 0u, b = 0u, c = 0u, d = 0u;
        bool ok;
        if (id == BUILTIN_NAT || id == BUILTIN_DYADIC) {
            ok = node_is_type1_dev(buf, s_nd, s_lv, ty);
        } else if (id == BUILTIN_BITSTRING) {
            ok = node_pi_dev(buf, s_nd, ty, a, b) && node_is_nat_dev(buf, s_nd, a, nat)
                && node_is_type1_dev(buf, s_nd, s_lv, b);
        } else if (id == BUILTIN_NAT_OP_BASE + 10u) { // LOG2
            ok = node_pi_dev(buf, s_nd, ty, a, b) && node_is_nat_dev(buf, s_nd, a, nat)
                && node_is_nat_dev(buf, s_nd, b, nat);
        } else {
            ok = node_pi_dev(buf, s_nd, ty, a, b) && node_is_nat_dev(buf, s_nd, a, nat)
                && node_pi_dev(buf, s_nd, b, c, d) && node_is_nat_dev(buf, s_nd, c, nat)
                && node_is_nat_dev(buf, s_nd, d, nat);
        }
        if (!ok) return BAD;
    }
    return {VERDICT_ACCEPT, CODE_OK};
}

SBIR_HD static inline StepVerdict validate_sbir_buffer(const uint8_t* buf, size_t len) {
    static constexpr uint32_t REC_SIZES[11] = {16u, 4u, 4u, 16u, 32u, 32u, 64u, 16u, 16u, 16u, 48u};
    static constexpr uint8_t MAGIC[8] = {'S','B','I','R','\0','\0','v','1'};
    if (!buf || len < 832u) return {VERDICT_REJECT, CODE_BAD_REF};
    for (uint32_t i = 0; i < 8u; ++i) if (buf[i] != MAGIC[i]) return {VERDICT_REJECT, CODE_BAD_REF};
    uint32_t ver = rd_u32(buf, 8u);
    uint32_t flags = rd_u32(buf, 12u);
    uint32_t sec_cnt = rd_u32(buf, 16u);
    uint32_t step_b = rd_u32(buf, 20u);
    uint32_t max_l = rd_u32(buf, 24u);
    uint32_t lv_b = rd_u32(buf, 28u);
    uint32_t ctx_d = rd_u32(buf, 32u);
    if (ver != 1u || (flags & ~3u) != 0u || sec_cnt != 11u) return {VERDICT_REJECT, CODE_BAD_REF};
    if (step_b == 0u || step_b > 16777216u || max_l == 0u || max_l > 4096u
        || lv_b == 0u || lv_b > 65536u || ctx_d == 0u || ctx_d > 4096u)
        return {VERDICT_REJECT, CODE_BAD_REF};
    if (rd_u32(buf, 36u) != 0u) return {VERDICT_REJECT, CODE_BAD_REF};
    for (uint32_t i = 104u; i < 128u; ++i) if (buf[i] != 0u) return {VERDICT_REJECT, CODE_BAD_REF};

    uint8_t leaves[12][32];
    GpuSha256 h;
    h.init();
    h.u8(0x00u); h.u32_le(ver); h.u32_le(flags); h.u32_le(step_b);
    h.u32_le(max_l); h.u32_le(lv_b); h.u32_le(ctx_d);
    h.update(buf + 72u, 32u);
    h.final(leaves[0]);

    uint64_t exp_off = 832ULL;
    for (uint32_t i = 0; i < 11u; ++i) {
        uint32_t base = 128u + i * 64u;
        uint32_t kind = rd_u32(buf, base);
        uint32_t rsz = rd_u32(buf, base + 4u);
        uint32_t rcnt = rd_u32(buf, base + 8u);
        uint32_t sflags = rd_u32(buf, base + 12u);
        uint64_t off = rd_u64(buf, base + 16u);
        uint64_t blen = rd_u64(buf, base + 24u);
        if (kind != i || rsz != REC_SIZES[i] || sflags != 0u) return {VERDICT_REJECT, CODE_BAD_REF};
        if ((off % 16ULL) != 0ULL || off != exp_off) return {VERDICT_REJECT, CODE_BAD_REF};
        if (static_cast<uint64_t>(rcnt) * static_cast<uint64_t>(rsz) != blen) return {VERDICT_REJECT, CODE_BAD_REF};
        if (off > static_cast<uint64_t>(len) || blen > static_cast<uint64_t>(len) - off) return {VERDICT_REJECT, CODE_BAD_REF};
        uint64_t end = off + blen;
        if (end > 0xFFFFFFFFFFFFFFF0ULL) return {VERDICT_REJECT, CODE_BAD_REF};
        uint64_t pend = (end + 15ULL) & ~15ULL;
        if (pend > static_cast<uint64_t>(len)) return {VERDICT_REJECT, CODE_BAD_REF};
        for (size_t p = static_cast<size_t>(end); p < static_cast<size_t>(pend); ++p) {
            if (buf[p] != 0u) return {VERDICT_REJECT, CODE_BAD_REF};
        }
        uint8_t sha[32];
        h.init();
        if (blen > 0u) h.update(buf + static_cast<size_t>(off), static_cast<size_t>(blen));
        h.final(sha);
        for (uint32_t k = 0; k < 32u; ++k) if (sha[k] != buf[base + 32u + k]) return {VERDICT_REJECT, CODE_BAD_REF};

        h.init();
        h.u8(0x00u); h.u32_le(kind); h.u32_le(rsz); h.u32_le(rcnt); h.u64_le(blen);
        h.update(sha, 32u);
        h.final(leaves[i + 1u]);
        exp_off = pend;
    }
    if (exp_off != static_cast<uint64_t>(len)) return {VERDICT_REJECT, CODE_BAD_REF};

    uint32_t n = 12u;
    uint8_t next[6][32];
    while (n > 1u) {
        uint32_t out_n = (n + 1u) / 2u;
        for (uint32_t i = 0; i < out_n; ++i) {
            uint32_t li = 2u * i;
            uint32_t ri = (li + 1u < n) ? (li + 1u) : li;
            h.init(); h.u8(0x01u); h.update(leaves[li], 32u); h.update(leaves[ri], 32u);
            h.final(next[i]);
        }
        for (uint32_t i = 0; i < out_n; ++i) for (uint32_t k = 0; k < 32u; ++k) leaves[i][k] = next[i][k];
        n = out_n;
    }
    for (uint32_t k = 0; k < 32u; ++k) if (leaves[0][k] != buf[40u + k]) return {VERDICT_REJECT, CODE_BAD_REF};

    StepVerdict rv = validate_records(buf);
    if (rv.status != VERDICT_ACCEPT) return rv;
    rv = validate_builtins_device(buf);
    if (rv.status != VERDICT_ACCEPT) return rv;

    // Validate ENGINE_TABLE (ban non-exact-integer engines) & forbidden axioms in DEPS
    SectionInfo s_eng = get_sec(buf, SEC_ENGINE_TABLE);
    for (uint32_t i = 0; i < s_eng.count; ++i) {
        uint32_t o = s_eng.offset + i * 16u;
        if (rd_u32(buf, o) == 0u || rd_u32(buf, o + 4u) != 1u || rd_u32(buf, o + 12u) != 0u)
            return {VERDICT_REJECT, CODE_UNKNOWN_RULE};
    }
    SectionInfo s_deps = get_sec(buf, SEC_DEPS);
    for (uint32_t i = 0; i < s_deps.count; ++i) {
        uint32_t o = s_deps.offset + i * 64u;
        if ((buf[o + 1u] & (1u << 4)) != 0u) return {VERDICT_REJECT, CODE_PREMISE_MISMATCH};
    }
    return {VERDICT_ACCEPT, CODE_OK};
}

#if (defined(__HIPCC__) || defined(__CUDACC__)) && !defined(SBIR_HIP_NOGPUINC)
SBIR_GLOBAL void k_check_sbir_stratum(
    const uint8_t* buf,
    uint32_t step_count,
    uint32_t target_level,
    StepVerdict* out_verdicts
) {
    uint32_t idx = blockIdx.x * blockDim.x + threadIdx.x;
    if (idx >= step_count) return;
    SectionInfo s_steps = get_sec(buf, SEC_STEPS);
    uint32_t level = rd_u32(buf, s_steps.offset + idx * 48 + 4);
    if (level == target_level) {
        out_verdicts[idx] = check_step_device(buf, idx);
    }
}
#endif

} // namespace sbir_gpu
