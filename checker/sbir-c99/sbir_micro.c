#include "sbir_micro.h"

/* =========================================================================
 * Safe Little-Endian Readers & Memory Helpers (Zero UB, Zero stdlib alloc)
 * ========================================================================= */

static int mem_eq(const uint8_t *a, const uint8_t *b, size_t n) {
    size_t i;
    for (i = 0; i < n; ++i) {
        if (a[i] != b[i]) return 0;
    }
    return 1;
}

static void mem_cpy(uint8_t *dst, const uint8_t *src, size_t n) {
    size_t i;
    for (i = 0; i < n; ++i) dst[i] = src[i];
}

static void mem_zero(uint8_t *dst, size_t n) {
    size_t i;
    for (i = 0; i < n; ++i) dst[i] = 0;
}

uint16_t sbir_rd_u16(const uint8_t *p, size_t off) {
    return (uint16_t)p[off] | ((uint16_t)p[off + 1] << 8);
}

uint32_t sbir_rd_u32(const uint8_t *p, size_t off) {
    return (uint32_t)p[off]
        | ((uint32_t)p[off + 1] << 8)
        | ((uint32_t)p[off + 2] << 16)
        | ((uint32_t)p[off + 3] << 24);
}

int32_t sbir_rd_i32(const uint8_t *p, size_t off) {
    uint32_t u = sbir_rd_u32(p, off);
    if (u <= 0x7FFFFFFFu) return (int32_t)u;
    return -(int32_t)(0xFFFFFFFFu - u) - 1;
}

uint64_t sbir_rd_u64(const uint8_t *p, size_t off) {
    return (uint64_t)sbir_rd_u32(p, off)
        | ((uint64_t)sbir_rd_u32(p, off + 4) << 32);
}

static void wr_u32_be(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)((v >> 24) & 0xFFu);
    p[1] = (uint8_t)((v >> 16) & 0xFFu);
    p[2] = (uint8_t)((v >> 8) & 0xFFu);
    p[3] = (uint8_t)(v & 0xFFu);
}

static void wr_u64_be(uint8_t *p, uint64_t v) {
    wr_u32_be(p, (uint32_t)(v >> 32));
    wr_u32_be(p + 4, (uint32_t)(v & 0xFFFFFFFFu));
}

/* =========================================================================
 * Pure-Integer SHA-256 & 12-Leaf Merkle Tree
 * ========================================================================= */

typedef struct {
    uint32_t state[8];
    uint64_t total_len;
    uint8_t  buf[64];
    size_t   buf_len;
} sha256_ctx_t;

static const uint32_t SHA_K[64] = {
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

static uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

static void sha256_compress(uint32_t state[8], const uint8_t block[64]) {
    uint32_t w[64];
    uint32_t a, b, c, d, e, f, g, h;
    uint32_t i;
    for (i = 0; i < 16u; ++i) {
        size_t o = (size_t)i * 4u;
        w[i] = ((uint32_t)block[o] << 24)
             | ((uint32_t)block[o + 1] << 16)
             | ((uint32_t)block[o + 2] << 8)
             | ((uint32_t)block[o + 3]);
    }
    for (i = 16u; i < 64u; ++i) {
        uint32_t s0 = rotr32(w[i - 15u], 7u) ^ rotr32(w[i - 15u], 18u) ^ (w[i - 15u] >> 3);
        uint32_t s1 = rotr32(w[i - 2u], 17u) ^ rotr32(w[i - 2u], 19u) ^ (w[i - 2u] >> 10);
        w[i] = w[i - 16u] + s0 + w[i - 7u] + s1;
    }
    a = state[0]; b = state[1]; c = state[2]; d = state[3];
    e = state[4]; f = state[5]; g = state[6]; h = state[7];
    for (i = 0; i < 64u; ++i) {
        uint32_t S1 = rotr32(e, 6u) ^ rotr32(e, 11u) ^ rotr32(e, 25u);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + SHA_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2u) ^ rotr32(a, 13u) ^ rotr32(a, 22u);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;
        h = g; g = f; f = e; e = d + temp1;
        d = c; c = b; b = a; a = temp1 + temp2;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

static void sha256_init(sha256_ctx_t *ctx) {
    ctx->state[0] = 0x6a09e667u; ctx->state[1] = 0xbb67ae85u;
    ctx->state[2] = 0x3c6ef372u; ctx->state[3] = 0xa54ff53au;
    ctx->state[4] = 0x510e527fu; ctx->state[5] = 0x9b05688cu;
    ctx->state[6] = 0x1f83d9abu; ctx->state[7] = 0x5be0cd19u;
    ctx->total_len = 0u;
    ctx->buf_len = 0u;
}

static void sha256_update(sha256_ctx_t *ctx, const uint8_t *data, size_t len) {
    size_t i = 0u;
    ctx->total_len += (uint64_t)len;
    if (ctx->buf_len > 0u) {
        size_t need = 64u - ctx->buf_len;
        size_t take = (len < need) ? len : need;
        mem_cpy(ctx->buf + ctx->buf_len, data, take);
        ctx->buf_len += take;
        i += take;
        if (ctx->buf_len == 64u) {
            sha256_compress(ctx->state, ctx->buf);
            ctx->buf_len = 0u;
        }
    }
    while (i + 64u <= len) {
        sha256_compress(ctx->state, data + i);
        i += 64u;
    }
    if (i < len) {
        size_t rem = len - i;
        mem_cpy(ctx->buf, data + i, rem);
        ctx->buf_len = rem;
    }
}

static void sha256_update_u8(sha256_ctx_t *ctx, uint8_t v) {
    ctx->total_len += 1u;
    ctx->buf[ctx->buf_len++] = v;
    if (ctx->buf_len == 64u) {
        sha256_compress(ctx->state, ctx->buf);
        ctx->buf_len = 0u;
    }
}

static void sha256_update_u16_le(sha256_ctx_t *ctx, uint16_t v) {
    uint8_t b[2];
    b[0] = (uint8_t)(v & 0xFFu);
    b[1] = (uint8_t)((v >> 8) & 0xFFu);
    sha256_update(ctx, b, 2u);
}

static void sha256_update_u32_le(sha256_ctx_t *ctx, uint32_t v) {
    uint8_t b[4];
    b[0] = (uint8_t)(v & 0xFFu);
    b[1] = (uint8_t)((v >> 8) & 0xFFu);
    b[2] = (uint8_t)((v >> 16) & 0xFFu);
    b[3] = (uint8_t)((v >> 24) & 0xFFu);
    sha256_update(ctx, b, 4u);
}

static void sha256_update_u64_le(sha256_ctx_t *ctx, uint64_t v) {
    sha256_update_u32_le(ctx, (uint32_t)(v & 0xFFFFFFFFu));
    sha256_update_u32_le(ctx, (uint32_t)(v >> 32));
}

static void sha256_final(sha256_ctx_t *ctx, uint8_t out[32]) {
    uint64_t bit_len = ctx->total_len * 8u;
    uint32_t i;
    sha256_update_u8(ctx, 0x80u);
    if (ctx->buf_len > 56u) {
        while (ctx->buf_len < 64u) {
            ctx->buf[ctx->buf_len++] = 0u;
        }
        sha256_compress(ctx->state, ctx->buf);
        ctx->buf_len = 0u;
    }
    while (ctx->buf_len < 56u) {
        ctx->buf[ctx->buf_len++] = 0u;
    }
    wr_u64_be(ctx->buf + 56u, bit_len);
    sha256_compress(ctx->state, ctx->buf);
    for (i = 0u; i < 8u; ++i) {
        wr_u32_be(out + (size_t)i * 4u, ctx->state[i]);
    }
}

void sbir_sha256(const uint8_t *data, size_t len, uint8_t out[32]) {
    sha256_ctx_t ctx;
    sha256_init(&ctx);
    if (len > 0u) sha256_update(&ctx, data, len);
    sha256_final(&ctx, out);
}

void sbir_merkle_root_12(const uint8_t *leaves_flat, uint8_t out[32]) {
    uint8_t cur[12][32];
    uint8_t next[6][32];
    uint32_t n = 12u;
    uint32_t i;
    for (i = 0u; i < 12u; ++i) mem_cpy(cur[i], leaves_flat + (size_t)i * 32u, 32u);
    while (n > 1u) {
        uint32_t out_n = (n + 1u) / 2u;
        for (i = 0u; i < out_n; ++i) {
            uint32_t li = 2u * i;
            uint32_t ri = (li + 1u < n) ? (li + 1u) : li;
            sha256_ctx_t ctx;
            sha256_init(&ctx);
            sha256_update_u8(&ctx, 0x01u);
            sha256_update(&ctx, cur[li], 32u);
            sha256_update(&ctx, cur[ri], 32u);
            sha256_final(&ctx, next[i]);
        }
        for (i = 0u; i < out_n; ++i) mem_cpy(cur[i], next[i], 32u);
        n = out_n;
    }
    mem_cpy(out, cur[0], 32u);
}

/* =========================================================================
 * BigNat / BigInt / DyadicBall Arithmetic (Zero Float, Zero Overflow UB)
 * ========================================================================= */

void sbir_bignat_zero(sbir_bignat_t *a) {
    a->len = 0u;
}

void sbir_bignat_norm(sbir_bignat_t *a) {
    while (a->len > 0u && a->w[a->len - 1u] == 0u) {
        a->len--;
    }
}

static uint32_t bignat_bit_len(const sbir_bignat_t *a) {
    uint32_t hi, b = 0u;
    if (a->len == 0u) return 0u;
    hi = a->w[a->len - 1u];
    while (hi > 0u) {
        hi >>= 1u;
        b++;
    }
    return (a->len - 1u) * 32u + b;
}

int sbir_bignat_cmp(const sbir_bignat_t *a, const sbir_bignat_t *b) {
    uint32_t i;
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    for (i = a->len; i > 0u; --i) {
        uint32_t idx = i - 1u;
        if (a->w[idx] != b->w[idx]) return (a->w[idx] < b->w[idx]) ? -1 : 1;
    }
    return 0;
}

int sbir_bignat_add(const sbir_bignat_t *a, const sbir_bignat_t *b, uint32_t max_l, sbir_bignat_t *out) {
    uint32_t cap = (max_l < SBIR_MAX_LIMBS_CAP) ? max_l : SBIR_MAX_LIMBS_CAP;
    uint32_t n = (a->len > b->len) ? a->len : b->len;
    uint64_t carry = 0u;
    uint32_t i;
    if (n > cap) return 0;
    for (i = 0u; i < n; ++i) {
        uint64_t av = (i < a->len) ? (uint64_t)a->w[i] : 0u;
        uint64_t bv = (i < b->len) ? (uint64_t)b->w[i] : 0u;
        uint64_t s = av + bv + carry;
        out->w[i] = (uint32_t)(s & 0xFFFFFFFFu);
        carry = s >> 32u;
    }
    out->len = n;
    if (carry != 0u) {
        if (n >= cap) return 0;
        out->w[n] = (uint32_t)carry;
        out->len = n + 1u;
    }
    sbir_bignat_norm(out);
    return 1;
}

void sbir_bignat_sub_trunc(const sbir_bignat_t *a, const sbir_bignat_t *b, sbir_bignat_t *out) {
    uint64_t borrow = 0u;
    uint32_t i;
    if (sbir_bignat_cmp(a, b) <= 0) {
        sbir_bignat_zero(out);
        return;
    }
    for (i = 0u; i < a->len; ++i) {
        uint64_t av = (uint64_t)a->w[i];
        uint64_t bv = (i < b->len) ? (uint64_t)b->w[i] : 0u;
        uint64_t sub = bv + borrow;
        if (av >= sub) {
            out->w[i] = (uint32_t)(av - sub);
            borrow = 0u;
        } else {
            out->w[i] = (uint32_t)((((uint64_t)1u << 32u) + av) - sub);
            borrow = 1u;
        }
    }
    out->len = a->len;
    sbir_bignat_norm(out);
}

int sbir_bignat_mul(const sbir_bignat_t *a, const sbir_bignat_t *b, uint32_t max_l, sbir_bignat_t *out) {
    uint32_t cap = (max_l < SBIR_MAX_LIMBS_CAP) ? max_l : SBIR_MAX_LIMBS_CAP;
    uint32_t need, i, j, eff;
    uint32_t tmp[SBIR_MAX_LIMBS_CAP + 1u];
    if (a->len == 0u || b->len == 0u) {
        sbir_bignat_zero(out);
        return 1;
    }
    if (a->len > cap || b->len > cap) return 0;
    need = a->len + b->len;
    if (need > cap + 1u) return 0;
    for (i = 0u; i < need; ++i) tmp[i] = 0u;
    for (i = 0u; i < a->len; ++i) {
        uint64_t carry = 0u;
        for (j = 0u; j < b->len; ++j) {
            uint64_t p = (uint64_t)a->w[i] * (uint64_t)b->w[j]
                       + (uint64_t)tmp[i + j] + carry;
            tmp[i + j] = (uint32_t)(p & 0xFFFFFFFFu);
            carry = p >> 32u;
        }
        tmp[i + b->len] = (uint32_t)carry;
    }
    eff = need;
    while (eff > 0u && tmp[eff - 1u] == 0u) eff--;
    if (eff > cap) return 0;
    out->len = eff;
    for (i = 0u; i < eff; ++i) out->w[i] = tmp[i];
    return 1;
}

int sbir_bignat_shl(const sbir_bignat_t *a, uint32_t bits, uint32_t max_l, sbir_bignat_t *out) {
    uint32_t cap = (max_l < SBIR_MAX_LIMBS_CAP) ? max_l : SBIR_MAX_LIMBS_CAP;
    uint32_t ws, bs, i, bl;
    if (a->len == 0u || bits == 0u) {
        *out = *a;
        return (out->len <= cap);
    }
    bl = bignat_bit_len(a);
    if (bits > cap * 32u || bl + bits > cap * 32u) return 0;
    ws = bits / 32u;
    bs = bits % 32u;
    for (i = 0u; i < cap; ++i) out->w[i] = 0u;
    if (bs == 0u) {
        for (i = 0u; i < a->len; ++i) out->w[ws + i] = a->w[i];
        out->len = a->len + ws;
    } else {
        uint32_t carry = 0u;
        for (i = 0u; i < a->len; ++i) {
            out->w[ws + i] = (a->w[i] << bs) | carry;
            carry = a->w[i] >> (32u - bs);
        }
        out->len = a->len + ws;
        if (carry != 0u) {
            if (out->len >= cap) return 0;
            out->w[out->len++] = carry;
        }
    }
    sbir_bignat_norm(out);
    return 1;
}

void sbir_bignat_shr(const sbir_bignat_t *a, uint32_t bits, sbir_bignat_t *out) {
    uint32_t ws, bs, i, new_len;
    if (a->len == 0u || bits == 0u) {
        *out = *a;
        return;
    }
    ws = bits / 32u;
    bs = bits % 32u;
    if (ws >= a->len) {
        sbir_bignat_zero(out);
        return;
    }
    new_len = a->len - ws;
    if (bs == 0u) {
        for (i = 0u; i < new_len; ++i) out->w[i] = a->w[i + ws];
    } else {
        for (i = 0u; i < new_len; ++i) {
            uint32_t lo = a->w[i + ws] >> bs;
            uint32_t hi = (i + ws + 1u < a->len) ? (a->w[i + ws + 1u] << (32u - bs)) : 0u;
            out->w[i] = lo | hi;
        }
    }
    out->len = new_len;
    sbir_bignat_norm(out);
}

int sbir_bignat_div_rem(const sbir_bignat_t *a, const sbir_bignat_t *b, uint32_t max_l, sbir_bignat_t *q, sbir_bignat_t *r) {
    uint32_t cap = (max_l < SBIR_MAX_LIMBS_CAP) ? max_l : SBIR_MAX_LIMBS_CAP;
    uint32_t total_bits, bit_idx, i;
    if (a->len > cap || b->len > cap) return 0;
    if (b->len == 0u) {
        sbir_bignat_zero(q);
        *r = *a;
        return 1;
    }
    if (sbir_bignat_cmp(a, b) < 0) {
        sbir_bignat_zero(q);
        *r = *a;
        return 1;
    }
    sbir_bignat_zero(q);
    sbir_bignat_zero(r);
    for (i = 0u; i < a->len; ++i) q->w[i] = 0u;
    q->len = a->len;
    total_bits = bignat_bit_len(a);
    for (bit_idx = total_bits; bit_idx > 0u; --bit_idx) {
        uint32_t k = bit_idx - 1u;
        uint32_t bit = (a->w[k / 32u] >> (k % 32u)) & 1u;
        sbir_bignat_t r_sh;
        if (!sbir_bignat_shl(r, 1u, cap, &r_sh)) return 0;
        *r = r_sh;
        if (bit != 0u) {
            if (r->len == 0u) {
                r->len = 1u;
                r->w[0] = 1u;
            } else {
                r->w[0] |= 1u;
            }
        }
        if (sbir_bignat_cmp(r, b) >= 0) {
            sbir_bignat_t r_sub;
            sbir_bignat_sub_trunc(r, b, &r_sub);
            *r = r_sub;
            q->w[k / 32u] |= (1u << (k % 32u));
        }
    }
    sbir_bignat_norm(q);
    sbir_bignat_norm(r);
    return 1;
}

static int bignat_gcd(const sbir_bignat_t *a_in, const sbir_bignat_t *b_in, uint32_t max_l, sbir_bignat_t *out) {
    sbir_bignat_t a = *a_in;
    sbir_bignat_t b = *b_in;
    sbir_bignat_t q, r;
    uint32_t guard = 0u;
    while (b.len > 0u) {
        if (++guard > 1000000u) return 0;
        if (!sbir_bignat_div_rem(&a, &b, max_l, &q, &r)) return 0;
        a = b;
        b = r;
    }
    *out = a;
    return 1;
}

static int bignat_pow_u32(const sbir_bignat_t *base_in, uint32_t exp, uint32_t max_l, sbir_bignat_t *out) {
    sbir_bignat_t res, base, tmp;
    sbir_bignat_zero(&res);
    res.len = 1u;
    res.w[0] = 1u;
    base = *base_in;
    while (exp > 0u) {
        if (exp & 1u) {
            if (!sbir_bignat_mul(&res, &base, max_l, &tmp)) return 0;
            res = tmp;
        }
        exp >>= 1u;
        if (exp > 0u) {
            if (!sbir_bignat_mul(&base, &base, max_l, &tmp)) return 0;
            base = tmp;
        }
    }
    *out = res;
    return 1;
}

/* BigInt helpers */
static void bigint_zero(sbir_bigint_t *a) {
    a->neg = 0u;
    sbir_bignat_zero(&a->mag);
}

static void bigint_fix_zero(sbir_bigint_t *a) {
    sbir_bignat_norm(&a->mag);
    if (a->mag.len == 0u) a->neg = 0u;
}

static int bigint_cmp(const sbir_bigint_t *a, const sbir_bigint_t *b) {
    int c;
    if (a->neg != b->neg) return a->neg ? -1 : 1;
    c = sbir_bignat_cmp(&a->mag, &b->mag);
    return a->neg ? -c : c;
}

static int bigint_add(const sbir_bigint_t *a, const sbir_bigint_t *b, uint32_t max_l, sbir_bigint_t *out) {
    if (a->neg == b->neg) {
        out->neg = a->neg;
        if (!sbir_bignat_add(&a->mag, &b->mag, max_l, &out->mag)) return 0;
        bigint_fix_zero(out);
        return 1;
    } else {
        int c = sbir_bignat_cmp(&a->mag, &b->mag);
        if (c == 0) {
            bigint_zero(out);
        } else if (c > 0) {
            out->neg = a->neg;
            sbir_bignat_sub_trunc(&a->mag, &b->mag, &out->mag);
        } else {
            out->neg = b->neg;
            sbir_bignat_sub_trunc(&b->mag, &a->mag, &out->mag);
        }
        bigint_fix_zero(out);
        return 1;
    }
}

static int bigint_sub(const sbir_bigint_t *a, const sbir_bigint_t *b, uint32_t max_l, sbir_bigint_t *out) {
    sbir_bigint_t nb = *b;
    if (nb.mag.len > 0u) nb.neg ^= 1u;
    return bigint_add(a, &nb, max_l, out);
}

static int bigint_mul(const sbir_bigint_t *a, const sbir_bigint_t *b, uint32_t max_l, sbir_bigint_t *out) {
    if (!sbir_bignat_mul(&a->mag, &b->mag, max_l, &out->mag)) return 0;
    out->neg = (uint8_t)(a->neg ^ b->neg);
    bigint_fix_zero(out);
    return 1;
}

static int bigint_shl(const sbir_bigint_t *a, uint32_t bits, uint32_t max_l, sbir_bigint_t *out) {
    if (!sbir_bignat_shl(&a->mag, bits, max_l, &out->mag)) return 0;
    out->neg = a->neg;
    bigint_fix_zero(out);
    return 1;
}

/* DyadicBall helpers */
static int checked_shift_diff(int32_t hi, int32_t lo, uint32_t max_l, uint32_t *out) {
    int64_t diff = (int64_t)hi - (int64_t)lo;
    uint32_t cap = (max_l < SBIR_MAX_LIMBS_CAP) ? max_l : SBIR_MAX_LIMBS_CAP;
    if (diff < 0 || diff > (int64_t)cap * 32) return 0;
    *out = (uint32_t)diff;
    return 1;
}

int sbir_dy_add(const sbir_dyadic_t *a, const sbir_dyadic_t *b, uint32_t max_l, sbir_dyadic_t *out) {
    int32_t me = (a->m_exp < b->m_exp) ? a->m_exp : b->m_exp;
    int32_t ee = (a->err_exp < b->err_exp) ? a->err_exp : b->err_exp;
    uint32_t s1, s2, es1, es2;
    sbir_bigint_t m1, m2;
    sbir_bignat_t e1, e2;

    if (!checked_shift_diff(a->m_exp, me, max_l, &s1)) return 0;
    if (!checked_shift_diff(b->m_exp, me, max_l, &s2)) return 0;
    if (!bigint_shl(&a->m, s1, max_l, &m1)) return 0;
    if (!bigint_shl(&b->m, s2, max_l, &m2)) return 0;
    if (!bigint_add(&m1, &m2, max_l, &out->m)) return 0;
    out->m_exp = me;

    if (!checked_shift_diff(a->err_exp, ee, max_l, &es1)) return 0;
    if (!checked_shift_diff(b->err_exp, ee, max_l, &es2)) return 0;
    if (!sbir_bignat_shl(&a->err, es1, max_l, &e1)) return 0;
    if (!sbir_bignat_shl(&b->err, es2, max_l, &e2)) return 0;
    if (!sbir_bignat_add(&e1, &e2, max_l, &out->err)) return 0;
    out->err_exp = ee;
    return 1;
}

int sbir_dy_sub(const sbir_dyadic_t *a, const sbir_dyadic_t *b, uint32_t max_l, sbir_dyadic_t *out) {
    sbir_dyadic_t nb = *b;
    if (nb.m.mag.len > 0u) nb.m.neg ^= 1u;
    return sbir_dy_add(a, &nb, max_l, out);
}

int sbir_dy_mul(const sbir_dyadic_t *a, const sbir_dyadic_t *b, uint32_t max_l, sbir_dyadic_t *out) {
    int64_t me64 = (int64_t)a->m_exp + (int64_t)b->m_exp;
    int64_t e1_64 = (int64_t)a->m_exp + (int64_t)b->err_exp;
    int64_t e2_64 = (int64_t)b->m_exp + (int64_t)a->err_exp;
    int64_t e3_64 = (int64_t)a->err_exp + (int64_t)b->err_exp;
    int32_t e1, e2, e3, ee;
    uint32_t sh1, sh2, sh3;
    sbir_bignat_t t1, t2, t3, t1s, t2s, t3s, sum12;

    if (me64 < -2147483647LL - 1LL || me64 > 2147483647LL) return 0;
    if (e1_64 < -2147483647LL - 1LL || e1_64 > 2147483647LL) return 0;
    if (e2_64 < -2147483647LL - 1LL || e2_64 > 2147483647LL) return 0;
    if (e3_64 < -2147483647LL - 1LL || e3_64 > 2147483647LL) return 0;
    if (!bigint_mul(&a->m, &b->m, max_l, &out->m)) return 0;
    out->m_exp = (int32_t)me64;

    e1 = (int32_t)e1_64;
    e2 = (int32_t)e2_64;
    e3 = (int32_t)e3_64;
    ee = e1;
    if (e2 < ee) ee = e2;
    if (e3 < ee) ee = e3;

    if (!sbir_bignat_mul(&a->m.mag, &b->err, max_l, &t1)) return 0;
    if (!sbir_bignat_mul(&b->m.mag, &a->err, max_l, &t2)) return 0;
    if (!sbir_bignat_mul(&a->err, &b->err, max_l, &t3)) return 0;
    if (!checked_shift_diff(e1, ee, max_l, &sh1)) return 0;
    if (!checked_shift_diff(e2, ee, max_l, &sh2)) return 0;
    if (!checked_shift_diff(e3, ee, max_l, &sh3)) return 0;
    if (!sbir_bignat_shl(&t1, sh1, max_l, &t1s)) return 0;
    if (!sbir_bignat_shl(&t2, sh2, max_l, &t2s)) return 0;
    if (!sbir_bignat_shl(&t3, sh3, max_l, &t3s)) return 0;
    if (!sbir_bignat_add(&t1s, &t2s, max_l, &sum12)) return 0;
    if (!sbir_bignat_add(&sum12, &t3s, max_l, &out->err)) return 0;
    out->err_exp = ee;
    return 1;
}

static int dy_endpoints(const sbir_dyadic_t *a, int32_t base, uint32_t max_l, sbir_bigint_t *lo, sbir_bigint_t *hi) {
    uint32_t sm, se;
    sbir_bigint_t ms, es;
    sbir_bignat_t es_nat;
    if (!checked_shift_diff(a->m_exp, base, max_l, &sm)) return 0;
    if (!checked_shift_diff(a->err_exp, base, max_l, &se)) return 0;
    if (!bigint_shl(&a->m, sm, max_l, &ms)) return 0;
    if (!sbir_bignat_shl(&a->err, se, max_l, &es_nat)) return 0;
    es.neg = 0u;
    es.mag = es_nat;
    if (!bigint_sub(&ms, &es, max_l, lo)) return 0;
    if (!bigint_add(&ms, &es, max_l, hi)) return 0;
    return 1;
}

int sbir_dy_lt(const sbir_dyadic_t *a, const sbir_dyadic_t *b, uint32_t max_l, int *out_res) {
    int32_t base = a->m_exp;
    sbir_bigint_t a_lo, a_hi, b_lo, b_hi;
    if (a->err_exp < base) base = a->err_exp;
    if (b->m_exp < base) base = b->m_exp;
    if (b->err_exp < base) base = b->err_exp;
    if (!dy_endpoints(a, base, max_l, &a_lo, &a_hi)) return 0;
    if (!dy_endpoints(b, base, max_l, &b_lo, &b_hi)) return 0;
    *out_res = (bigint_cmp(&a_hi, &b_lo) < 0) ? 1 : 0;
    return 1;
}

int sbir_dy_le(const sbir_dyadic_t *a, const sbir_dyadic_t *b, uint32_t max_l, int *out_res) {
    int32_t base = a->m_exp;
    sbir_bigint_t a_lo, a_hi, b_lo, b_hi;
    if (a->err_exp < base) base = a->err_exp;
    if (b->m_exp < base) base = b->m_exp;
    if (b->err_exp < base) base = b->err_exp;
    if (!dy_endpoints(a, base, max_l, &a_lo, &a_hi)) return 0;
    if (!dy_endpoints(b, base, max_l, &b_lo, &b_hi)) return 0;
    *out_res = (bigint_cmp(&a_hi, &b_lo) <= 0) ? 1 : 0;
    return 1;
}

int sbir_dy_strict_pos(const sbir_dyadic_t *a, uint32_t max_l, int *out_res) {
    int32_t base = (a->m_exp < a->err_exp) ? a->m_exp : a->err_exp;
    sbir_bigint_t lo, hi;
    if (!dy_endpoints(a, base, max_l, &lo, &hi)) return 0;
    *out_res = (lo.neg == 0u && lo.mag.len > 0u) ? 1 : 0;
    return 1;
}

int sbir_dy_contains_zero(const sbir_dyadic_t *a, uint32_t max_l, int *out_res) {
    int32_t base = (a->m_exp < a->err_exp) ? a->m_exp : a->err_exp;
    sbir_bigint_t lo, hi;
    sbir_bigint_t z;
    bigint_zero(&z);
    if (!dy_endpoints(a, base, max_l, &lo, &hi)) return 0;
    *out_res = (bigint_cmp(&lo, &z) <= 0 && bigint_cmp(&z, &hi) <= 0) ? 1 : 0;
    return 1;
}

/* =========================================================================
 * View Accessors & Structural Hashing
 * ========================================================================= */

static uint32_t sec_count(const sbir_view_t *v, uint32_t kind) {
    return v->sections[kind].record_count;
}

static size_t sec_off(const sbir_view_t *v, uint32_t kind) {
    return (size_t)v->sections[kind].offset;
}

static int view_limb(const sbir_view_t *v, uint32_t idx, uint32_t *out) {
    if (idx >= sec_count(v, SBIR_SEC_LIMBS)) return 0;
    *out = sbir_rd_u32(v->bytes, sec_off(v, SBIR_SEC_LIMBS) + (size_t)idx * 4u);
    return 1;
}

static int view_list_elem(const sbir_view_t *v, uint32_t idx, uint32_t *out) {
    if (idx >= sec_count(v, SBIR_SEC_LISTS)) return 0;
    *out = sbir_rd_u32(v->bytes, sec_off(v, SBIR_SEC_LISTS) + (size_t)idx * 4u);
    return 1;
}

static int check_limb_slice(const sbir_view_t *v, uint32_t off, uint32_t len) {
    uint32_t hi = 0u;
    if (len > v->max_limbs) return 0;
    if (off > sec_count(v, SBIR_SEC_LIMBS) || len > sec_count(v, SBIR_SEC_LIMBS) - off) return 0;
    if (len > 0u) {
        if (!view_limb(v, off + len - 1u, &hi) || hi == 0u) return 0;
    }
    return 1;
}

static int check_list_slice(const sbir_view_t *v, uint32_t off, uint32_t len) {
    if (off > sec_count(v, SBIR_SEC_LISTS) || len > sec_count(v, SBIR_SEC_LISTS) - off) return 0;
    return 1;
}

typedef struct {
    uint8_t  tag;
    uint32_t a;
    uint32_t b;
    uint32_t depth;
} level_rec_t;

static int view_level(const sbir_view_t *v, uint32_t idx, level_rec_t *out) {
    size_t o;
    if (idx >= sec_count(v, SBIR_SEC_LEVELS)) return 0;
    o = sec_off(v, SBIR_SEC_LEVELS) + (size_t)idx * 16u;
    out->tag = v->bytes[o];
    out->a = sbir_rd_u32(v->bytes, o + 4u);
    out->b = sbir_rd_u32(v->bytes, o + 8u);
    out->depth = sbir_rd_u32(v->bytes, o + 12u);
    return 1;
}

typedef struct {
    uint8_t  tag;
    uint8_t  flags;
    uint32_t a;
    uint32_t b;
    uint32_t c;
    uint32_t lbv;
    uint32_t hash_lo;
    uint32_t hash_hi;
} node_rec_t;

static int view_node(const sbir_view_t *v, uint32_t idx, node_rec_t *out) {
    size_t o;
    if (idx >= sec_count(v, SBIR_SEC_NODES)) return 0;
    o = sec_off(v, SBIR_SEC_NODES) + (size_t)idx * 32u;
    out->tag = v->bytes[o];
    out->flags = v->bytes[o + 1u];
    out->a = sbir_rd_u32(v->bytes, o + 4u);
    out->b = sbir_rd_u32(v->bytes, o + 8u);
    out->c = sbir_rd_u32(v->bytes, o + 12u);
    out->lbv = sbir_rd_u32(v->bytes, o + 16u);
    out->hash_lo = sbir_rd_u32(v->bytes, o + 20u);
    out->hash_hi = sbir_rd_u32(v->bytes, o + 24u);
    return 1;
}

typedef struct {
    uint8_t  kind;
    uint8_t  flags;
    uint16_t num_uparams;
    uint32_t ty_node;
    uint32_t val_node;
    uint32_t spec_off;
    uint32_t spec_len;
    uint32_t aux0;
    uint32_t aux1;
    uint32_t aux2;
    uint8_t  stmt_digest[32];
} dep_rec_t;

static int view_dep(const sbir_view_t *v, uint32_t idx, dep_rec_t *out) {
    size_t o;
    if (idx >= sec_count(v, SBIR_SEC_DEPS)) return 0;
    o = sec_off(v, SBIR_SEC_DEPS) + (size_t)idx * 64u;
    out->kind = v->bytes[o];
    out->flags = v->bytes[o + 1u];
    out->num_uparams = sbir_rd_u16(v->bytes, o + 2u);
    out->ty_node = sbir_rd_u32(v->bytes, o + 4u);
    out->val_node = sbir_rd_u32(v->bytes, o + 8u);
    out->spec_off = sbir_rd_u32(v->bytes, o + 12u);
    out->spec_len = sbir_rd_u32(v->bytes, o + 16u);
    out->aux0 = sbir_rd_u32(v->bytes, o + 20u);
    out->aux1 = sbir_rd_u32(v->bytes, o + 24u);
    out->aux2 = sbir_rd_u32(v->bytes, o + 28u);
    mem_cpy(out->stmt_digest, v->bytes + o + 32u, 32u);
    return 1;
}

/* Errata 1 (spec §2a): `node` is Const(d, []) with d the builtin of id `id`.
   Valid only after validate_builtins accepted the view. */
static int is_builtin_const(const sbir_view_t *v, uint32_t node, uint32_t id) {
    node_rec_t n;
    dep_rec_t d;
    if (!view_node(v, node, &n) || n.tag != SBIR_NODE_CONST || n.c != 0u) return 0;
    if (!view_dep(v, n.a, &d)) return 0;
    return (d.flags & SBIR_DEP_FLAG_BUILTIN) != 0u && d.aux0 == id;
}

static int node_is_type1(const sbir_view_t *v, uint32_t node) {
    node_rec_t n;
    level_rec_t l, z;
    if (!view_node(v, node, &n) || n.tag != SBIR_NODE_SORT) return 0;
    if (!view_level(v, n.a, &l) || l.tag != SBIR_LVL_SUCC) return 0;
    return view_level(v, l.a, &z) && z.tag == SBIR_LVL_ZERO;
}

static int node_is_nat(const sbir_view_t *v, uint32_t node, uint32_t nat_dep) {
    node_rec_t n;
    return nat_dep != SBIR_NONE_U32 && view_node(v, node, &n) && n.tag == SBIR_NODE_CONST
        && n.a == nat_dep && n.c == 0u;
}

/* Returns 1 if every DEP_FLAG_BUILTIN dependency is well formed; else 0 and *bad. */
static int validate_builtins(const sbir_view_t *v, uint32_t *bad, uint32_t *count) {
    uint32_t i, ndeps = sec_count(v, SBIR_SEC_DEPS), nat = SBIR_NONE_U32;
    uint32_t seen_lo = 0u; /* ids 0..31 */
    *count = 0u;
    for (i = 0u; i < ndeps; ++i) {
        dep_rec_t d;
        uint32_t id;
        int valid_id;
        if (!view_dep(v, i, &d)) { *bad = i; return 0; }
        if ((d.flags & SBIR_DEP_FLAG_BUILTIN) == 0u) continue;
        id = d.aux0;
        valid_id = id == SBIR_BUILTIN_NAT || id == SBIR_BUILTIN_BITSTRING || id == SBIR_BUILTIN_DYADIC
            || (id >= SBIR_BUILTIN_NAT_OP_BASE + 1u && id <= SBIR_BUILTIN_NAT_OP_BASE + 15u);
        if (d.flags != SBIR_DEP_FLAG_BUILTIN || d.kind != SBIR_DEP_AXIOM || d.val_node != SBIR_NONE_U32
            || d.num_uparams != 0u || d.spec_len != 0u || d.aux1 != 0u || d.aux2 != 0u || !valid_id
            || ((seen_lo >> id) & 1u) != 0u) {
            *bad = i; return 0;
        }
        seen_lo |= (1u << id);
        if (id == SBIR_BUILTIN_NAT) nat = i;
        *count += 1u;
    }
    for (i = 0u; i < ndeps; ++i) {
        dep_rec_t d;
        node_rec_t p, q;
        int ok = 0;
        if (!view_dep(v, i, &d)) { *bad = i; return 0; }
        if ((d.flags & SBIR_DEP_FLAG_BUILTIN) == 0u) continue;
        if (d.aux0 == SBIR_BUILTIN_NAT || d.aux0 == SBIR_BUILTIN_DYADIC) {
            ok = node_is_type1(v, d.ty_node);
        } else if (d.aux0 == SBIR_BUILTIN_BITSTRING) {
            ok = view_node(v, d.ty_node, &p) && p.tag == SBIR_NODE_PI
                && node_is_nat(v, p.a, nat) && node_is_type1(v, p.b);
        } else if (d.aux0 == SBIR_BUILTIN_NAT_OP_BASE + SBIR_NAT_OP_LOG2) {
            ok = view_node(v, d.ty_node, &p) && p.tag == SBIR_NODE_PI
                && node_is_nat(v, p.a, nat) && node_is_nat(v, p.b, nat);
        } else {
            ok = view_node(v, d.ty_node, &p) && p.tag == SBIR_NODE_PI && node_is_nat(v, p.a, nat)
                && view_node(v, p.b, &q) && q.tag == SBIR_NODE_PI
                && node_is_nat(v, q.a, nat) && node_is_nat(v, q.b, nat);
        }
        if (!ok) { *bad = i; return 0; }
    }
    return 1;
}

typedef struct {
    uint32_t parent;
    uint32_t ty_node;
    uint32_t val_node;
    uint32_t depth;
} ctx_rec_t;

static int view_ctx(const sbir_view_t *v, uint32_t idx, ctx_rec_t *out) {
    size_t o;
    if (idx >= sec_count(v, SBIR_SEC_CONTEXTS)) return 0;
    o = sec_off(v, SBIR_SEC_CONTEXTS) + (size_t)idx * 16u;
    out->parent = sbir_rd_u32(v->bytes, o);
    out->ty_node = sbir_rd_u32(v->bytes, o + 4u);
    out->val_node = sbir_rd_u32(v->bytes, o + 8u);
    out->depth = sbir_rd_u32(v->bytes, o + 12u);
    return 1;
}

typedef struct {
    uint8_t  kind;
    uint8_t  rule;
    uint16_t flags;
    uint32_t level;
    uint32_t ctx_id;
    uint32_t r[8];
} step_rec_t;

static int view_step(const sbir_view_t *v, uint32_t idx, step_rec_t *out) {
    size_t o;
    uint32_t j;
    if (idx >= sec_count(v, SBIR_SEC_STEPS)) return 0;
    o = sec_off(v, SBIR_SEC_STEPS) + (size_t)idx * 48u;
    out->kind = v->bytes[o];
    out->rule = v->bytes[o + 1u];
    out->flags = sbir_rd_u16(v->bytes, o + 2u);
    out->level = sbir_rd_u32(v->bytes, o + 4u);
    out->ctx_id = sbir_rd_u32(v->bytes, o + 8u);
    for (j = 0u; j < 8u; ++j) {
        out->r[j] = sbir_rd_u32(v->bytes, o + 12u + (size_t)j * 4u);
    }
    return 1;
}

static void hash_node_structural(const sbir_view_t *v, sha256_ctx_t *h, uint32_t node_id) {
    node_rec_t n;
    if (view_node(v, node_id, &n)) {
        sha256_update_u8(h, n.tag);
        sha256_update_u32_le(h, n.hash_lo);
        sha256_update_u32_le(h, n.hash_hi);
    }
}

static void hash_level(const sbir_view_t *v, sha256_ctx_t *h, uint32_t lv_id) {
    level_rec_t lv;
    if (view_level(v, lv_id, &lv)) {
        sha256_update_u8(h, lv.tag);
        sha256_update_u32_le(h, lv.a);
        sha256_update_u32_le(h, lv.b);
    }
}

static void compute_node_hash64(const sbir_view_t *v, const node_rec_t *n, uint32_t *hlo, uint32_t *hhi) {
    sha256_ctx_t h;
    uint8_t d[32];
    uint32_t k;
    sha256_init(&h);
    sha256_update_u8(&h, 0x03u);
    sha256_update_u8(&h, n->tag);
    if (n->tag == SBIR_NODE_SORT) {
        hash_level(v, &h, n->a);
    } else if (n->tag == SBIR_NODE_BVAR) {
        sha256_update_u32_le(&h, n->a);
    } else if (n->tag == SBIR_NODE_CONST) {
        sha256_update_u32_le(&h, n->a);
        sha256_update_u32_le(&h, n->c);
        for (k = 0u; k < n->c; ++k) {
            uint32_t lv = 0u;
            if (view_list_elem(v, n->b + k, &lv)) hash_level(v, &h, lv);
        }
    } else if (n->tag == SBIR_NODE_APP || n->tag == SBIR_NODE_LAM || n->tag == SBIR_NODE_PI) {
        hash_node_structural(v, &h, n->a);
        hash_node_structural(v, &h, n->b);
    } else if (n->tag == SBIR_NODE_LET) {
        hash_node_structural(v, &h, n->a);
        hash_node_structural(v, &h, n->b);
        hash_node_structural(v, &h, n->c);
    } else if (n->tag == SBIR_NODE_PROJ) {
        sha256_update_u32_le(&h, n->a);
        sha256_update_u32_le(&h, n->b);
        hash_node_structural(v, &h, n->c);
    } else if (n->tag == SBIR_NODE_LIT_NAT) {
        sha256_update_u32_le(&h, n->b);
        for (k = 0u; k < n->b; ++k) {
            uint32_t w = 0u;
            if (view_limb(v, n->a + k, &w)) sha256_update_u32_le(&h, w);
        }
    } else if (n->tag == SBIR_NODE_LIT_BITSTRING) {
        if (n->a < sec_count(v, SBIR_SEC_BITSTRINGS)) {
            size_t bo = sec_off(v, SBIR_SEC_BITSTRINGS) + (size_t)n->a * 16u;
            uint32_t blen = sbir_rd_u32(v->bytes, bo);
            uint32_t woff = sbir_rd_u32(v->bytes, bo + 4u);
            uint64_t words64 = ((uint64_t)blen + 31ull) / 32ull;
            sha256_update_u32_le(&h, blen);
            if (words64 <= (uint64_t)v->max_limbs) {
                uint32_t words = (uint32_t)words64;
                for (k = 0u; k < words; ++k) {
                    uint32_t w = 0u;
                    if (view_limb(v, woff + k, &w)) sha256_update_u32_le(&h, w);
                }
            }
        }
    } else if (n->tag == SBIR_NODE_LIT_DYADIC) {
        if (n->a < sec_count(v, SBIR_SEC_DYADICS)) {
            size_t dyo = sec_off(v, SBIR_SEC_DYADICS) + (size_t)n->a * 32u;
            uint8_t ms = v->bytes[dyo];
            uint32_t moff = sbir_rd_u32(v->bytes, dyo + 4u);
            uint32_t mlen = sbir_rd_u32(v->bytes, dyo + 8u);
            uint32_t mexp = sbir_rd_u32(v->bytes, dyo + 12u);
            uint32_t eoff = sbir_rd_u32(v->bytes, dyo + 16u);
            uint32_t elen = sbir_rd_u32(v->bytes, dyo + 20u);
            uint32_t eexp = sbir_rd_u32(v->bytes, dyo + 24u);
            sha256_update_u8(&h, ms);
            sha256_update_u32_le(&h, mlen);
            for (k = 0u; k < mlen; ++k) {
                uint32_t w = 0u;
                if (view_limb(v, moff + k, &w)) sha256_update_u32_le(&h, w);
            }
            sha256_update_u32_le(&h, mexp);
            sha256_update_u32_le(&h, elen);
            for (k = 0u; k < elen; ++k) {
                uint32_t w = 0u;
                if (view_limb(v, eoff + k, &w)) sha256_update_u32_le(&h, w);
            }
            sha256_update_u32_le(&h, eexp);
        }
    }
    sha256_final(&h, d);
    *hlo = sbir_rd_u32(d, 0u);
    *hhi = sbir_rd_u32(d, 4u);
}

static void compute_dep_digest(const sbir_view_t *v, const dep_rec_t *dep, uint8_t out[32]) {
    sha256_ctx_t h;
    uint32_t k;
    sha256_init(&h);
    sha256_update_u8(&h, 0x02u);
    sha256_update_u8(&h, dep->kind);
    sha256_update_u8(&h, (uint8_t)(dep->flags & (uint8_t)(~SBIR_DEP_FLAG_IS_LOCAL_DECL)));
    sha256_update_u16_le(&h, dep->num_uparams);
    hash_node_structural(v, &h, dep->ty_node);
    if (dep->val_node != SBIR_NONE_U32) {
        sha256_update_u8(&h, 1u);
        hash_node_structural(v, &h, dep->val_node);
    } else {
        sha256_update_u8(&h, 0u);
    }
    sha256_update_u32_le(&h, dep->aux0);
    sha256_update_u32_le(&h, dep->aux1);
    sha256_update_u32_le(&h, dep->aux2);
    sha256_update_u32_le(&h, dep->spec_len);
    for (k = 0u; k < dep->spec_len; ++k) {
        uint32_t w = 0u;
        if (view_list_elem(v, dep->spec_off + k, &w)) sha256_update_u32_le(&h, w);
    }
    sha256_final(&h, out);
}

/* =========================================================================
 * Header, Section Directory & Structural Validation
 * ========================================================================= */

static const uint32_t CANON_RECORD_SIZES[SBIR_SECTION_COUNT] = {
    16u, 4u, 4u, 16u, 32u, 32u, 64u, 16u, 16u, 16u, 48u
};

sbir_verdict_t sbir_parse_view(const uint8_t *buf, size_t len, sbir_view_t *out, uint32_t *out_code, uint32_t *out_loc) {
    static const uint8_t MAGIC[8] = {'S','B','I','R','\0','\0','v','1'};
    uint8_t leaves[12][32];
    uint8_t root[32];
    uint64_t expected_off;
    uint32_t i;
    sha256_ctx_t lh;

    *out_code = SBIR_CODE_FORMAT;
    *out_loc = 0u;
    if (!buf || !out || len < SBIR_DIR_END) return SBIR_REJECT;
    if (!mem_eq(buf, MAGIC, 8u)) return SBIR_REJECT;

    out->bytes = buf;
    out->len = len;
    out->version = sbir_rd_u32(buf, 8u);
    if (out->version != 1u) return SBIR_REJECT;
    out->flags = sbir_rd_u32(buf, 12u);
    if ((out->flags & ~SBIR_HEADER_FLAGS_VALID_MASK) != 0u) return SBIR_REJECT;
    out->section_count = sbir_rd_u32(buf, 16u);
    if (out->section_count != SBIR_SECTION_COUNT) return SBIR_REJECT;

    out->step_budget = sbir_rd_u32(buf, 20u);
    out->max_limbs = sbir_rd_u32(buf, 24u);
    out->level_budget = sbir_rd_u32(buf, 28u);
    out->max_ctx_depth = sbir_rd_u32(buf, 32u);
    if (out->step_budget == 0u || out->step_budget > SBIR_MAX_STEP_BUDGET
        || out->max_limbs == 0u || out->max_limbs > SBIR_MAX_LIMBS_CAP
        || out->level_budget == 0u || out->level_budget > SBIR_MAX_LEVEL_BUDGET
        || out->max_ctx_depth == 0u || out->max_ctx_depth > SBIR_MAX_CTX_DEPTH_CAP) {
        return SBIR_REJECT;
    }
    if (sbir_rd_u32(buf, 36u) != 0u) return SBIR_REJECT;
    mem_cpy(out->core_merkle_root, buf + 40u, 32u);
    mem_cpy(out->decl_digest, buf + 72u, 32u);
    for (i = 104u; i < 128u; ++i) {
        if (buf[i] != 0u) return SBIR_REJECT;
    }

    sha256_init(&lh);
    sha256_update_u8(&lh, 0x00u);
    sha256_update_u32_le(&lh, out->version);
    sha256_update_u32_le(&lh, out->flags);
    sha256_update_u32_le(&lh, out->step_budget);
    sha256_update_u32_le(&lh, out->max_limbs);
    sha256_update_u32_le(&lh, out->level_budget);
    sha256_update_u32_le(&lh, out->max_ctx_depth);
    sha256_update(&lh, out->decl_digest, 32u);
    sha256_final(&lh, leaves[0]);

    expected_off = (uint64_t)SBIR_DIR_END;
    for (i = 0u; i < SBIR_SECTION_COUNT; ++i) {
        size_t base = SBIR_HEADER_SIZE + (size_t)i * SBIR_SECTION_ENTRY_SIZE;
        uint32_t kind = sbir_rd_u32(buf, base);
        uint32_t rec_sz = sbir_rd_u32(buf, base + 4u);
        uint32_t rec_cnt = sbir_rd_u32(buf, base + 8u);
        uint32_t sflags = sbir_rd_u32(buf, base + 12u);
        uint64_t off = sbir_rd_u64(buf, base + 16u);
        uint64_t blen = sbir_rd_u64(buf, base + 24u);
        uint64_t end, padded_end;
        uint8_t actual_sha[32];
        size_t p;

        if (kind != i || rec_sz != CANON_RECORD_SIZES[i] || sflags != 0u) return SBIR_REJECT;
        if ((off % 16u) != 0u || off != expected_off) return SBIR_REJECT;
        if ((uint64_t)rec_cnt * (uint64_t)rec_sz != blen) return SBIR_REJECT;
        if (off > (uint64_t)len || blen > (uint64_t)len - off) return SBIR_REJECT;
        end = off + blen;
        if (end > (uint64_t)len - 0u || end > UINT64_MAX - 15u) return SBIR_REJECT;
        padded_end = (end + 15u) & ~(uint64_t)15u;
        if (padded_end > (uint64_t)len) return SBIR_REJECT;
        for (p = (size_t)end; p < (size_t)padded_end; ++p) {
            if (buf[p] != 0u) return SBIR_REJECT;
        }

        mem_cpy(out->sections[i].sha256, buf + base + 32u, 32u);
        sbir_sha256(buf + (size_t)off, (size_t)blen, actual_sha);
        if (!mem_eq(actual_sha, out->sections[i].sha256, 32u)) {
            *out_code = SBIR_CODE_MERKLE;
            *out_loc = i;
            return SBIR_REJECT;
        }

        sha256_init(&lh);
        sha256_update_u8(&lh, 0x00u);
        sha256_update_u32_le(&lh, kind);
        sha256_update_u32_le(&lh, rec_sz);
        sha256_update_u32_le(&lh, rec_cnt);
        sha256_update_u64_le(&lh, blen);
        sha256_update(&lh, out->sections[i].sha256, 32u);
        sha256_final(&lh, leaves[i + 1u]);

        out->sections[i].kind = kind;
        out->sections[i].record_size = rec_sz;
        out->sections[i].record_count = rec_cnt;
        out->sections[i].flags = sflags;
        out->sections[i].offset = off;
        out->sections[i].byte_len = blen;
        expected_off = padded_end;
    }

    if (expected_off != (uint64_t)len) return SBIR_REJECT;
    sbir_merkle_root_12(&leaves[0][0], root);
    if (!mem_eq(root, out->core_merkle_root, 32u)) {
        *out_code = SBIR_CODE_MERKLE;
        return SBIR_REJECT;
    }

    /* Validate LEVELS */
    for (i = 0u; i < sec_count(out, SBIR_SEC_LEVELS); ++i) {
        size_t o = sec_off(out, SBIR_SEC_LEVELS) + (size_t)i * 16u;
        level_rec_t lv, la, lb;
        uint32_t exp_d = 0u;
        if (buf[o + 1u] != 0u || buf[o + 2u] != 0u || buf[o + 3u] != 0u) return SBIR_REJECT;
        if (!view_level(out, i, &lv)) return SBIR_REJECT;
        if (lv.tag == SBIR_LVL_ZERO) {
            if (lv.a != 0u || lv.b != 0u) return SBIR_REJECT;
        } else if (lv.tag == SBIR_LVL_PARAM) {
            if (lv.b != 0u) return SBIR_REJECT;
        } else if (lv.tag == SBIR_LVL_SUCC) {
            if (lv.a >= i || lv.b != 0u || !view_level(out, lv.a, &la)) return SBIR_REJECT;
            exp_d = la.depth + 1u;
        } else if (lv.tag == SBIR_LVL_MAX || lv.tag == SBIR_LVL_IMAX) {
            if (lv.a >= i || lv.b >= i || !view_level(out, lv.a, &la) || !view_level(out, lv.b, &lb)) return SBIR_REJECT;
            exp_d = ((la.depth > lb.depth) ? la.depth : lb.depth) + 1u;
        } else {
            return SBIR_REJECT;
        }
        if (lv.depth != exp_d || exp_d > out->level_budget) return SBIR_REJECT;
    }

    /* Validate BITSTRINGS */
    for (i = 0u; i < sec_count(out, SBIR_SEC_BITSTRINGS); ++i) {
        size_t o = sec_off(out, SBIR_SEC_BITSTRINGS) + (size_t)i * 16u;
        uint32_t blen = sbir_rd_u32(buf, o);
        uint32_t woff = sbir_rd_u32(buf, o + 4u);
        uint32_t bflags = sbir_rd_u32(buf, o + 8u);
        uint32_t res = sbir_rd_u32(buf, o + 12u);
        uint64_t words64 = ((uint64_t)blen + 31ull) / 32ull;
        uint32_t words;
        uint32_t rem = blen % 32u;
        if (bflags != 0u || res != 0u || words64 > (uint64_t)out->max_limbs) return SBIR_REJECT;
        words = (uint32_t)words64;
        if (woff > sec_count(out, SBIR_SEC_LIMBS) || words > sec_count(out, SBIR_SEC_LIMBS) - woff) return SBIR_REJECT;
        if (rem != 0u && words > 0u) {
            uint32_t last = 0u;
            uint32_t mask = (1u << rem) - 1u;
            if (!view_limb(out, woff + words - 1u, &last) || (last & ~mask) != 0u) return SBIR_REJECT;
        }
    }

    /* Validate DYADICS */
    for (i = 0u; i < sec_count(out, SBIR_SEC_DYADICS); ++i) {
        size_t o = sec_off(out, SBIR_SEC_DYADICS) + (size_t)i * 32u;
        uint8_t ms = buf[o];
        uint32_t moff = sbir_rd_u32(buf, o + 4u);
        uint32_t mlen = sbir_rd_u32(buf, o + 8u);
        uint32_t eoff = sbir_rd_u32(buf, o + 16u);
        uint32_t elen = sbir_rd_u32(buf, o + 20u);
        if (buf[o + 1u] != 0u || sbir_rd_u16(buf, o + 2u) != 0u || sbir_rd_u32(buf, o + 28u) != 0u) return SBIR_REJECT;
        if (ms > 1u || (mlen == 0u && ms != 0u)) return SBIR_REJECT;
        if (!check_limb_slice(out, moff, mlen) || !check_limb_slice(out, eoff, elen)) return SBIR_REJECT;
    }

    /* Validate NODES */
    for (i = 0u; i < sec_count(out, SBIR_SEC_NODES); ++i) {
        size_t o = sec_off(out, SBIR_SEC_NODES) + (size_t)i * 32u;
        node_rec_t n, na, nb, nc;
        uint32_t exp_lbv = 0u, hlo = 0u, hhi = 0u, k;
        if (sbir_rd_u16(buf, o + 2u) != 0u || sbir_rd_u32(buf, o + 28u) != 0u) return SBIR_REJECT;
        if (!view_node(out, i, &n)) return SBIR_REJECT;
        if (n.tag == SBIR_NODE_SORT) {
            if (n.a >= sec_count(out, SBIR_SEC_LEVELS) || n.b != 0u || n.c != 0u) return SBIR_REJECT;
        } else if (n.tag == SBIR_NODE_BVAR) {
            if (n.b != 0u || n.c != 0u || n.a == UINT32_MAX) return SBIR_REJECT;
            exp_lbv = n.a + 1u;
        } else if (n.tag == SBIR_NODE_CONST) {
            if (n.a >= sec_count(out, SBIR_SEC_DEPS) || !check_list_slice(out, n.b, n.c)) return SBIR_REJECT;
            for (k = 0u; k < n.c; ++k) {
                uint32_t lv = 0u;
                if (!view_list_elem(out, n.b + k, &lv) || lv >= sec_count(out, SBIR_SEC_LEVELS)) return SBIR_REJECT;
            }
        } else if (n.tag == SBIR_NODE_APP) {
            if (n.a >= i || n.b >= i || n.c != 0u || !view_node(out, n.a, &na) || !view_node(out, n.b, &nb)) return SBIR_REJECT;
            exp_lbv = (na.lbv > nb.lbv) ? na.lbv : nb.lbv;
        } else if (n.tag == SBIR_NODE_LAM || n.tag == SBIR_NODE_PI) {
            uint32_t bsub;
            if (n.a >= i || n.b >= i || n.c != 0u || !view_node(out, n.a, &na) || !view_node(out, n.b, &nb)) return SBIR_REJECT;
            bsub = (nb.lbv > 0u) ? (nb.lbv - 1u) : 0u;
            exp_lbv = (na.lbv > bsub) ? na.lbv : bsub;
        } else if (n.tag == SBIR_NODE_LET) {
            uint32_t csub, m;
            if (n.a >= i || n.b >= i || n.c >= i || !view_node(out, n.a, &na) || !view_node(out, n.b, &nb) || !view_node(out, n.c, &nc)) return SBIR_REJECT;
            csub = (nc.lbv > 0u) ? (nc.lbv - 1u) : 0u;
            m = (na.lbv > nb.lbv) ? na.lbv : nb.lbv;
            exp_lbv = (m > csub) ? m : csub;
        } else if (n.tag == SBIR_NODE_PROJ) {
            if (n.a >= sec_count(out, SBIR_SEC_DEPS) || n.c >= i || !view_node(out, n.c, &nc)) return SBIR_REJECT;
            exp_lbv = nc.lbv;
        } else if (n.tag == SBIR_NODE_LIT_NAT) {
            if (n.c != 0u || !check_limb_slice(out, n.a, n.b)) return SBIR_REJECT;
        } else if (n.tag == SBIR_NODE_LIT_BITSTRING) {
            if (n.a >= sec_count(out, SBIR_SEC_BITSTRINGS) || n.b != 0u || n.c != 0u) return SBIR_REJECT;
        } else if (n.tag == SBIR_NODE_LIT_DYADIC) {
            if (n.a >= sec_count(out, SBIR_SEC_DYADICS) || n.b != 0u || n.c != 0u) return SBIR_REJECT;
        } else {
            return SBIR_REJECT;
        }
        if (n.lbv != exp_lbv) return SBIR_REJECT;
        compute_node_hash64(out, &n, &hlo, &hhi);
        if (n.hash_lo != hlo || n.hash_hi != hhi) return SBIR_REJECT;
    }

    /* Validate DEPS */
    for (i = 0u; i < sec_count(out, SBIR_SEC_DEPS); ++i) {
        dep_rec_t d;
        node_rec_t tn, vn;
        uint8_t dig[32];
        if (!view_dep(out, i, &d)) return SBIR_REJECT;
        if (d.kind > SBIR_DEP_OPAQUE || (d.flags & ~SBIR_DEP_FLAGS_VALID_MASK) != 0u) return SBIR_REJECT;
        if (!view_node(out, d.ty_node, &tn) || tn.lbv != 0u) return SBIR_REJECT;
        if (d.val_node != SBIR_NONE_U32) {
            if (!view_node(out, d.val_node, &vn) || vn.lbv != 0u) return SBIR_REJECT;
        }
        if (!check_list_slice(out, d.spec_off, d.spec_len)) return SBIR_REJECT;
        compute_dep_digest(out, &d, dig);
        if (!mem_eq(dig, d.stmt_digest, 32u)) return SBIR_REJECT;
    }

    /* Validate ENGINE_TABLE */
    for (i = 0u; i < sec_count(out, SBIR_SEC_ENGINE_TABLE); ++i) {
        size_t o = sec_off(out, SBIR_SEC_ENGINE_TABLE) + (size_t)i * 16u;
        uint32_t eid = sbir_rd_u32(buf, o);
        uint32_t exact = sbir_rd_u32(buf, o + 4u);
        uint32_t eflags = sbir_rd_u32(buf, o + 12u);
        if (eid == 0u || exact != 1u || eflags != 0u) return SBIR_REJECT;
    }

    /* Validate VM_CODE flags */
    for (i = 0u; i < sec_count(out, SBIR_SEC_VM_CODE); ++i) {
        size_t o = sec_off(out, SBIR_SEC_VM_CODE) + (size_t)i * 16u;
        if (sbir_rd_u16(buf, o + 2u) != 0u) return SBIR_REJECT;
    }

    /* Validate CONTEXTS */
    for (i = 0u; i < sec_count(out, SBIR_SEC_CONTEXTS); ++i) {
        ctx_rec_t c, pc;
        uint32_t exp_d;
        if (!view_ctx(out, i, &c)) return SBIR_REJECT;
        if (c.ty_node >= sec_count(out, SBIR_SEC_NODES)) return SBIR_REJECT;
        if (c.val_node != SBIR_NONE_U32 && c.val_node >= sec_count(out, SBIR_SEC_NODES)) return SBIR_REJECT;
        if (c.parent == SBIR_NONE_U32) {
            exp_d = 1u;
        } else {
            if (c.parent >= i || !view_ctx(out, c.parent, &pc)) return SBIR_REJECT;
            exp_d = pc.depth + 1u;
        }
        if (c.depth != exp_d || exp_d > out->max_ctx_depth) return SBIR_REJECT;
    }

    /* Validate STEPS reserved0 & ctx_id */
    for (i = 0u; i < sec_count(out, SBIR_SEC_STEPS); ++i) {
        size_t o = sec_off(out, SBIR_SEC_STEPS) + (size_t)i * 48u;
        step_rec_t st;
        if (sbir_rd_u32(buf, o + 44u) != 0u) return SBIR_REJECT;
        if (!view_step(out, i, &st)) return SBIR_REJECT;
        if (st.ctx_id != SBIR_NONE_U32 && st.ctx_id >= sec_count(out, SBIR_SEC_CONTEXTS)) return SBIR_REJECT;
    }

    *out_code = SBIR_CODE_OK;
    return SBIR_ACCEPT;
}

/* =========================================================================
 * Non-Recursive Structural Equality, Shift, Subst & Level Equivalence
 * ========================================================================= */

#ifdef SBIR_BMC_SMALL_BOUNDS
#define MAX_TRAV_STACK 8u
#else
#define MAX_TRAV_STACK 512u
#endif

static sbir_verdict_t levels_struct_eq(const sbir_view_t *v, uint32_t a, uint32_t b, int *out_eq) {
    uint32_t sa[MAX_TRAV_STACK], sb[MAX_TRAV_STACK];
    uint32_t sp = 0u;
    sa[sp] = a; sb[sp] = b; sp++;
    while (sp > 0u) {
        level_rec_t la, lb;
        sp--;
        if (sa[sp] == sb[sp]) continue;
        if (!view_level(v, sa[sp], &la) || !view_level(v, sb[sp], &lb) || la.tag != lb.tag) {
            *out_eq = 0;
            return SBIR_ACCEPT;
        }
        if (la.tag == SBIR_LVL_ZERO) {
            continue;
        } else if (la.tag == SBIR_LVL_PARAM) {
            if (la.a != lb.a) { *out_eq = 0; return SBIR_ACCEPT; }
        } else if (la.tag == SBIR_LVL_SUCC) {
            if (sp >= MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            sa[sp] = la.a; sb[sp] = lb.a; sp++;
        } else if (la.tag == SBIR_LVL_MAX || la.tag == SBIR_LVL_IMAX) {
            if (sp + 2u > MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            sa[sp] = la.a; sb[sp] = lb.a; sp++;
            sa[sp] = la.b; sb[sp] = lb.b; sp++;
        } else {
            *out_eq = 0;
            return SBIR_ACCEPT;
        }
    }
    *out_eq = 1;
    return SBIR_ACCEPT;
}

static sbir_verdict_t nodes_struct_eq(const sbir_view_t *v, uint32_t a, uint32_t b, int *out_eq) {
    uint32_t sa[MAX_TRAV_STACK], sb[MAX_TRAV_STACK];
    uint32_t sp = 0u;
    sa[sp] = a; sb[sp] = b; sp++;
    while (sp > 0u) {
        node_rec_t na, nb;
        uint32_t k;
        sp--;
        if (sa[sp] == sb[sp]) continue;
        if (!view_node(v, sa[sp], &na) || !view_node(v, sb[sp], &nb)) {
            *out_eq = 0; return SBIR_ACCEPT;
        }
        if (na.tag != nb.tag || na.hash_lo != nb.hash_lo || na.hash_hi != nb.hash_hi) {
            *out_eq = 0; return SBIR_ACCEPT;
        }
        if (na.tag == SBIR_NODE_SORT) {
            int eq = 0;
            if (levels_struct_eq(v, na.a, nb.a, &eq) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
            if (!eq) { *out_eq = 0; return SBIR_ACCEPT; }
        } else if (na.tag == SBIR_NODE_BVAR) {
            if (na.a != nb.a) { *out_eq = 0; return SBIR_ACCEPT; }
        } else if (na.tag == SBIR_NODE_CONST) {
            if (na.a != nb.a || na.c != nb.c) { *out_eq = 0; return SBIR_ACCEPT; }
            for (k = 0u; k < na.c; ++k) {
                uint32_t la = 0u, lb = 0u;
                int eq = 0;
                if (!view_list_elem(v, na.b + k, &la) || !view_list_elem(v, nb.b + k, &lb)) {
                    *out_eq = 0; return SBIR_ACCEPT;
                }
                if (levels_struct_eq(v, la, lb, &eq) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
                if (!eq) { *out_eq = 0; return SBIR_ACCEPT; }
            }
        } else if (na.tag == SBIR_NODE_APP || na.tag == SBIR_NODE_LAM || na.tag == SBIR_NODE_PI) {
            if (sp + 2u > MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            sa[sp] = na.a; sb[sp] = nb.a; sp++;
            sa[sp] = na.b; sb[sp] = nb.b; sp++;
        } else if (na.tag == SBIR_NODE_LET) {
            if (sp + 3u > MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            sa[sp] = na.a; sb[sp] = nb.a; sp++;
            sa[sp] = na.b; sb[sp] = nb.b; sp++;
            sa[sp] = na.c; sb[sp] = nb.c; sp++;
        } else if (na.tag == SBIR_NODE_PROJ) {
            if (na.a != nb.a || na.b != nb.b) { *out_eq = 0; return SBIR_ACCEPT; }
            if (sp >= MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            sa[sp] = na.c; sb[sp] = nb.c; sp++;
        } else if (na.tag == SBIR_NODE_LIT_NAT) {
            if (na.b != nb.b) { *out_eq = 0; return SBIR_ACCEPT; }
            for (k = 0u; k < na.b; ++k) {
                uint32_t wa = 0u, wb = 0u;
                if (!view_limb(v, na.a + k, &wa) || !view_limb(v, nb.a + k, &wb) || wa != wb) {
                    *out_eq = 0; return SBIR_ACCEPT;
                }
            }
        } else if (na.tag == SBIR_NODE_LIT_BITSTRING) {
            size_t ba, bb;
            uint32_t bl_a, bl_b, wa, wb, words;
            uint64_t words64;
            if (na.a >= sec_count(v, SBIR_SEC_BITSTRINGS) || nb.a >= sec_count(v, SBIR_SEC_BITSTRINGS)) {
                *out_eq = 0; return SBIR_ACCEPT;
            }
            ba = sec_off(v, SBIR_SEC_BITSTRINGS) + (size_t)na.a * 16u;
            bb = sec_off(v, SBIR_SEC_BITSTRINGS) + (size_t)nb.a * 16u;
            bl_a = sbir_rd_u32(v->bytes, ba);
            bl_b = sbir_rd_u32(v->bytes, bb);
            if (bl_a != bl_b) { *out_eq = 0; return SBIR_ACCEPT; }
            wa = sbir_rd_u32(v->bytes, ba + 4u);
            wb = sbir_rd_u32(v->bytes, bb + 4u);
            words64 = ((uint64_t)bl_a + 31ull) / 32ull;
            if (words64 > (uint64_t)v->max_limbs) { *out_eq = 0; return SBIR_ACCEPT; }
            words = (uint32_t)words64;
            for (k = 0u; k < words; ++k) {
                uint32_t la = 0u, lb = 0u;
                if (!view_limb(v, wa + k, &la) || !view_limb(v, wb + k, &lb) || la != lb) {
                    *out_eq = 0; return SBIR_ACCEPT;
                }
            }
        } else if (na.tag == SBIR_NODE_LIT_DYADIC) {
            size_t da, db;
            uint32_t mla, mlb, ela, elb, moa, mob, eoa, eob;
            if (na.a >= sec_count(v, SBIR_SEC_DYADICS) || nb.a >= sec_count(v, SBIR_SEC_DYADICS)) {
                *out_eq = 0; return SBIR_ACCEPT;
            }
            da = sec_off(v, SBIR_SEC_DYADICS) + (size_t)na.a * 32u;
            db = sec_off(v, SBIR_SEC_DYADICS) + (size_t)nb.a * 32u;
            mla = sbir_rd_u32(v->bytes, da + 8u);
            mlb = sbir_rd_u32(v->bytes, db + 8u);
            ela = sbir_rd_u32(v->bytes, da + 20u);
            elb = sbir_rd_u32(v->bytes, db + 20u);
            if (v->bytes[da] != v->bytes[db] || mla != mlb || ela != elb
                || sbir_rd_u32(v->bytes, da + 12u) != sbir_rd_u32(v->bytes, db + 12u)
                || sbir_rd_u32(v->bytes, da + 24u) != sbir_rd_u32(v->bytes, db + 24u)) {
                *out_eq = 0; return SBIR_ACCEPT;
            }
            moa = sbir_rd_u32(v->bytes, da + 4u); mob = sbir_rd_u32(v->bytes, db + 4u);
            eoa = sbir_rd_u32(v->bytes, da + 16u); eob = sbir_rd_u32(v->bytes, db + 16u);
            for (k = 0u; k < mla; ++k) {
                uint32_t wa = 0u, wb = 0u;
                if (!view_limb(v, moa + k, &wa) || !view_limb(v, mob + k, &wb) || wa != wb) {
                    *out_eq = 0; return SBIR_ACCEPT;
                }
            }
            for (k = 0u; k < ela; ++k) {
                uint32_t wa = 0u, wb = 0u;
                if (!view_limb(v, eoa + k, &wa) || !view_limb(v, eob + k, &wb) || wa != wb) {
                    *out_eq = 0; return SBIR_ACCEPT;
                }
            }
        } else {
            *out_eq = 0; return SBIR_ACCEPT;
        }
    }
    *out_eq = 1;
    return SBIR_ACCEPT;
}

typedef struct {
    uint32_t src;
    uint32_t dst;
    uint32_t cutoff;
} shift_frame_t;

static sbir_verdict_t check_shift(const sbir_view_t *v, uint32_t src, uint32_t delta, uint32_t cutoff, uint32_t dst, int *out_ok) {
    shift_frame_t stk[MAX_TRAV_STACK];
    uint32_t sp = 0u;
    stk[sp].src = src; stk[sp].dst = dst; stk[sp].cutoff = cutoff; sp++;
    while (sp > 0u) {
        shift_frame_t f = stk[--sp];
        node_rec_t ns, nd;
        if (!view_node(v, f.src, &ns) || !view_node(v, f.dst, &nd)) {
            *out_ok = 0; return SBIR_ACCEPT;
        }
        if (delta == 0u || ns.lbv <= f.cutoff) {
            int eq = 0;
            if (nodes_struct_eq(v, f.src, f.dst, &eq) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
            if (!eq) { *out_ok = 0; return SBIR_ACCEPT; }
            continue;
        }
        if (ns.tag != nd.tag) { *out_ok = 0; return SBIR_ACCEPT; }
        if (ns.tag == SBIR_NODE_BVAR) {
            uint32_t exp_idx = ns.a;
            if (ns.a >= f.cutoff) {
                if (ns.a > UINT32_MAX - delta) { *out_ok = 0; return SBIR_ACCEPT; }
                exp_idx = ns.a + delta;
            }
            if (nd.a != exp_idx) { *out_ok = 0; return SBIR_ACCEPT; }
        } else if (ns.tag == SBIR_NODE_APP) {
            if (sp + 2u > MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            stk[sp].src = ns.a; stk[sp].dst = nd.a; stk[sp].cutoff = f.cutoff; sp++;
            stk[sp].src = ns.b; stk[sp].dst = nd.b; stk[sp].cutoff = f.cutoff; sp++;
        } else if (ns.tag == SBIR_NODE_LAM || ns.tag == SBIR_NODE_PI) {
            if (sp + 2u > MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            stk[sp].src = ns.a; stk[sp].dst = nd.a; stk[sp].cutoff = f.cutoff; sp++;
            stk[sp].src = ns.b; stk[sp].dst = nd.b; stk[sp].cutoff = f.cutoff + 1u; sp++;
        } else if (ns.tag == SBIR_NODE_LET) {
            if (sp + 3u > MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            stk[sp].src = ns.a; stk[sp].dst = nd.a; stk[sp].cutoff = f.cutoff; sp++;
            stk[sp].src = ns.b; stk[sp].dst = nd.b; stk[sp].cutoff = f.cutoff; sp++;
            stk[sp].src = ns.c; stk[sp].dst = nd.c; stk[sp].cutoff = f.cutoff + 1u; sp++;
        } else if (ns.tag == SBIR_NODE_PROJ) {
            if (ns.a != nd.a || ns.b != nd.b) { *out_ok = 0; return SBIR_ACCEPT; }
            if (sp >= MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            stk[sp].src = ns.c; stk[sp].dst = nd.c; stk[sp].cutoff = f.cutoff; sp++;
        } else {
            int eq = 0;
            if (nodes_struct_eq(v, f.src, f.dst, &eq) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
            if (!eq) { *out_ok = 0; return SBIR_ACCEPT; }
        }
    }
    *out_ok = 1;
    return SBIR_ACCEPT;
}

typedef struct {
    uint32_t body;
    uint32_t dst;
    uint32_t under;
} subst_frame_t;

static sbir_verdict_t check_subst(const sbir_view_t *v, uint32_t body, uint32_t arg, uint32_t dst, int *out_ok) {
    subst_frame_t stk[MAX_TRAV_STACK];
    uint32_t sp = 0u;
    stk[sp].body = body; stk[sp].dst = dst; stk[sp].under = 0u; sp++;
    while (sp > 0u) {
        subst_frame_t f = stk[--sp];
        node_rec_t nb, nd;
        if (!view_node(v, f.body, &nb) || !view_node(v, f.dst, &nd)) {
            *out_ok = 0; return SBIR_ACCEPT;
        }
        if (nb.lbv <= f.under) {
            int eq = 0;
            if (nodes_struct_eq(v, f.body, f.dst, &eq) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
            if (!eq) { *out_ok = 0; return SBIR_ACCEPT; }
            continue;
        }
        if (nb.tag == SBIR_NODE_BVAR) {
            if (nb.a == f.under) {
                int sh_ok = 0;
                if (check_shift(v, arg, f.under, 0u, f.dst, &sh_ok) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
                if (!sh_ok) { *out_ok = 0; return SBIR_ACCEPT; }
            } else if (nb.a > f.under) {
                if (nd.tag != SBIR_NODE_BVAR || nd.a != nb.a - 1u) { *out_ok = 0; return SBIR_ACCEPT; }
            } else {
                if (nd.tag != SBIR_NODE_BVAR || nd.a != nb.a) { *out_ok = 0; return SBIR_ACCEPT; }
            }
        } else if (nb.tag == SBIR_NODE_APP) {
            if (nd.tag != SBIR_NODE_APP || sp + 2u > MAX_TRAV_STACK) {
                if (nd.tag != SBIR_NODE_APP) { *out_ok = 0; return SBIR_ACCEPT; }
                return SBIR_INCONCLUSIVE;
            }
            stk[sp].body = nb.a; stk[sp].dst = nd.a; stk[sp].under = f.under; sp++;
            stk[sp].body = nb.b; stk[sp].dst = nd.b; stk[sp].under = f.under; sp++;
        } else if (nb.tag == SBIR_NODE_LAM || nb.tag == SBIR_NODE_PI) {
            if (nd.tag != nb.tag) { *out_ok = 0; return SBIR_ACCEPT; }
            if (sp + 2u > MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            stk[sp].body = nb.a; stk[sp].dst = nd.a; stk[sp].under = f.under; sp++;
            stk[sp].body = nb.b; stk[sp].dst = nd.b; stk[sp].under = f.under + 1u; sp++;
        } else if (nb.tag == SBIR_NODE_LET) {
            if (nd.tag != SBIR_NODE_LET) { *out_ok = 0; return SBIR_ACCEPT; }
            if (sp + 3u > MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            stk[sp].body = nb.a; stk[sp].dst = nd.a; stk[sp].under = f.under; sp++;
            stk[sp].body = nb.b; stk[sp].dst = nd.b; stk[sp].under = f.under; sp++;
            stk[sp].body = nb.c; stk[sp].dst = nd.c; stk[sp].under = f.under + 1u; sp++;
        } else if (nb.tag == SBIR_NODE_PROJ) {
            if (nd.tag != SBIR_NODE_PROJ || nb.a != nd.a || nb.b != nd.b) { *out_ok = 0; return SBIR_ACCEPT; }
            if (sp >= MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            stk[sp].body = nb.c; stk[sp].dst = nd.c; stk[sp].under = f.under; sp++;
        } else {
            int eq = 0;
            if (nodes_struct_eq(v, f.body, f.dst, &eq) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
            if (!eq) { *out_ok = 0; return SBIR_ACCEPT; }
        }
    }
    *out_ok = 1;
    return SBIR_ACCEPT;
}

typedef struct {
    uint32_t src;
    uint32_t dst;
} pair_frame_t;

static sbir_verdict_t check_level_inst_level(const sbir_view_t *v, uint32_t src, uint32_t loff, uint32_t llen, uint32_t dst, int *out_ok) {
    pair_frame_t stk[MAX_TRAV_STACK];
    uint32_t sp = 0u;
    stk[sp].src = src; stk[sp].dst = dst; sp++;
    while (sp > 0u) {
        pair_frame_t f = stk[--sp];
        level_rec_t ls, ld;
        if (!view_level(v, f.src, &ls) || !view_level(v, f.dst, &ld)) {
            *out_ok = 0; return SBIR_ACCEPT;
        }
        if (ls.tag == SBIR_LVL_ZERO) {
            if (ld.tag != SBIR_LVL_ZERO) { *out_ok = 0; return SBIR_ACCEPT; }
        } else if (ls.tag == SBIR_LVL_PARAM) {
            if (ls.a < llen) {
                uint32_t repl = 0u;
                int eq = 0;
                if (!view_list_elem(v, loff + ls.a, &repl)) { *out_ok = 0; return SBIR_ACCEPT; }
                if (levels_struct_eq(v, repl, f.dst, &eq) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
                if (!eq) { *out_ok = 0; return SBIR_ACCEPT; }
            } else {
                if (ld.tag != SBIR_LVL_PARAM || ld.a != ls.a) { *out_ok = 0; return SBIR_ACCEPT; }
            }
        } else if (ls.tag == SBIR_LVL_SUCC) {
            if (ld.tag != SBIR_LVL_SUCC) { *out_ok = 0; return SBIR_ACCEPT; }
            if (sp >= MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            stk[sp].src = ls.a; stk[sp].dst = ld.a; sp++;
        } else if (ls.tag == SBIR_LVL_MAX || ls.tag == SBIR_LVL_IMAX) {
            if (ld.tag != ls.tag) { *out_ok = 0; return SBIR_ACCEPT; }
            if (sp + 2u > MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            stk[sp].src = ls.a; stk[sp].dst = ld.a; sp++;
            stk[sp].src = ls.b; stk[sp].dst = ld.b; sp++;
        } else {
            *out_ok = 0; return SBIR_ACCEPT;
        }
    }
    *out_ok = 1;
    return SBIR_ACCEPT;
}

static sbir_verdict_t check_level_inst_node(const sbir_view_t *v, uint32_t src, uint32_t loff, uint32_t llen, uint32_t dst, int *out_ok) {
    pair_frame_t stk[MAX_TRAV_STACK];
    uint32_t sp = 0u;
    stk[sp].src = src; stk[sp].dst = dst; sp++;
    while (sp > 0u) {
        pair_frame_t f = stk[--sp];
        node_rec_t ns, nd;
        uint32_t k;
        if (!view_node(v, f.src, &ns) || !view_node(v, f.dst, &nd) || ns.tag != nd.tag) {
            *out_ok = 0; return SBIR_ACCEPT;
        }
        if (ns.tag == SBIR_NODE_SORT) {
            int ok = 0;
            if (check_level_inst_level(v, ns.a, loff, llen, nd.a, &ok) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
            if (!ok) { *out_ok = 0; return SBIR_ACCEPT; }
        } else if (ns.tag == SBIR_NODE_CONST) {
            if (ns.a != nd.a || ns.c != nd.c) { *out_ok = 0; return SBIR_ACCEPT; }
            for (k = 0u; k < ns.c; ++k) {
                uint32_t la = 0u, lb = 0u;
                int ok = 0;
                if (!view_list_elem(v, ns.b + k, &la) || !view_list_elem(v, nd.b + k, &lb)) {
                    *out_ok = 0; return SBIR_ACCEPT;
                }
                if (check_level_inst_level(v, la, loff, llen, lb, &ok) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
                if (!ok) { *out_ok = 0; return SBIR_ACCEPT; }
            }
        } else if (ns.tag == SBIR_NODE_APP || ns.tag == SBIR_NODE_LAM || ns.tag == SBIR_NODE_PI) {
            if (sp + 2u > MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            stk[sp].src = ns.a; stk[sp].dst = nd.a; sp++;
            stk[sp].src = ns.b; stk[sp].dst = nd.b; sp++;
        } else if (ns.tag == SBIR_NODE_LET) {
            if (sp + 3u > MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            stk[sp].src = ns.a; stk[sp].dst = nd.a; sp++;
            stk[sp].src = ns.b; stk[sp].dst = nd.b; sp++;
            stk[sp].src = ns.c; stk[sp].dst = nd.c; sp++;
        } else if (ns.tag == SBIR_NODE_PROJ) {
            if (ns.a != nd.a || ns.b != nd.b) { *out_ok = 0; return SBIR_ACCEPT; }
            if (sp >= MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            stk[sp].src = ns.c; stk[sp].dst = nd.c; sp++;
        } else {
            int eq = 0;
            if (nodes_struct_eq(v, f.src, f.dst, &eq) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
            if (!eq) { *out_ok = 0; return SBIR_ACCEPT; }
        }
    }
    *out_ok = 1;
    return SBIR_ACCEPT;
}

/* =========================================================================
 * Non-Recursive Universe Level Equivalence (IMax Case-Splitting)
 * ========================================================================= */

#ifdef SBIR_BMC_SMALL_BOUNDS
#define MAX_IMAX_PARAMS  4u
#define MAX_MF_PARAMS    4u
#define SBIR_LVL_STK_CAP 8u
#else
#define MAX_IMAX_PARAMS  12u
#define MAX_MF_PARAMS    16u
#define SBIR_LVL_STK_CAP 64u
#endif

typedef struct {
    uint32_t const_min;
    uint32_t len;
    uint32_t pid[MAX_MF_PARAMS];
    uint32_t off[MAX_MF_PARAMS];
} max_form_t;

static void mf_zero(max_form_t *mf) {
    mf->const_min = 0u;
    mf->len = 0u;
}

static int mf_is_zero(const max_form_t *mf) {
    return (mf->const_min == 0u && mf->len == 0u);
}

static int mf_succ(max_form_t *mf) {
    uint32_t i;
    if (mf->const_min == UINT32_MAX) return 0;
    mf->const_min++;
    for (i = 0u; i < mf->len; ++i) {
        if (mf->off[i] == UINT32_MAX) return 0;
        mf->off[i]++;
    }
    return 1;
}

static int mf_max(const max_form_t *a, const max_form_t *b, max_form_t *out) {
    uint32_t i, j;
    *out = *a;
    if (b->const_min > out->const_min) out->const_min = b->const_min;
    for (i = 0u; i < b->len; ++i) {
        uint32_t p = b->pid[i];
        uint32_t off = b->off[i];
        uint32_t pos = 0u;
        int found = 0;
        while (pos < out->len && out->pid[pos] < p) pos++;
        if (pos < out->len && out->pid[pos] == p) {
            if (off > out->off[pos]) out->off[pos] = off;
            found = 1;
        }
        if (!found) {
            if (out->len >= MAX_MF_PARAMS) return 0;
            for (j = out->len; j > pos; --j) {
                out->pid[j] = out->pid[j - 1u];
                out->off[j] = out->off[j - 1u];
            }
            out->pid[pos] = p;
            out->off[pos] = off;
            out->len++;
        }
        if (off > out->const_min) out->const_min = off;
    }
    return 1;
}

static int mf_eq(const max_form_t *a, const max_form_t *b) {
    uint32_t i;
    if (a->const_min != b->const_min || a->len != b->len) return 0;
    for (i = 0u; i < a->len; ++i) {
        if (a->pid[i] != b->pid[i] || a->off[i] != b->off[i]) return 0;
    }
    return 1;
}

typedef struct {
    uint32_t id;
    uint8_t  in_rhs;
} imax_collect_frame_t;

static sbir_verdict_t collect_imax_rhs_params(
    const sbir_view_t *v, uint32_t root, uint8_t init_rhs,
    uint32_t params[MAX_IMAX_PARAMS], uint32_t *nparams, uint32_t *budget
) {
    imax_collect_frame_t stk[MAX_TRAV_STACK];
    uint32_t sp = 0u;
    stk[sp].id = root; stk[sp].in_rhs = init_rhs; sp++;
    while (sp > 0u) {
        imax_collect_frame_t f = stk[--sp];
        level_rec_t lv;
        if (*budget == 0u) return SBIR_INCONCLUSIVE;
        (*budget)--;
        if (!view_level(v, f.id, &lv)) return SBIR_INCONCLUSIVE;
        if (lv.tag == SBIR_LVL_ZERO) {
            continue;
        } else if (lv.tag == SBIR_LVL_PARAM) {
            if (f.in_rhs) {
                uint32_t pos = 0u, j;
                while (pos < *nparams && params[pos] < lv.a) pos++;
                if (pos == *nparams || params[pos] != lv.a) {
                    if (*nparams >= MAX_IMAX_PARAMS) return SBIR_INCONCLUSIVE;
                    for (j = *nparams; j > pos; --j) params[j] = params[j - 1u];
                    params[pos] = lv.a;
                    (*nparams)++;
                }
            }
        } else if (lv.tag == SBIR_LVL_SUCC) {
            if (sp >= MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            stk[sp].id = lv.a; stk[sp].in_rhs = f.in_rhs; sp++;
        } else if (lv.tag == SBIR_LVL_MAX) {
            if (sp + 2u > MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            stk[sp].id = lv.a; stk[sp].in_rhs = f.in_rhs; sp++;
            stk[sp].id = lv.b; stk[sp].in_rhs = f.in_rhs; sp++;
        } else if (lv.tag == SBIR_LVL_IMAX) {
            if (sp + 2u > MAX_TRAV_STACK) return SBIR_INCONCLUSIVE;
            stk[sp].id = lv.a; stk[sp].in_rhs = f.in_rhs; sp++;
            stk[sp].id = lv.b; stk[sp].in_rhs = 1u; sp++;
        } else {
            return SBIR_INCONCLUSIVE;
        }
    }
    return SBIR_ACCEPT;
}

typedef struct {
    uint32_t   id;
    uint8_t    stage;
    max_form_t left;
} eval_lv_frame_t;

static sbir_verdict_t eval_level_branch(
    const sbir_view_t *v, uint32_t root, const uint32_t params[MAX_IMAX_PARAMS],
    uint32_t nparams, uint32_t pos_mask, uint32_t *budget, max_form_t *out
) {
    eval_lv_frame_t stk[SBIR_LVL_STK_CAP];
    uint32_t sp = 0u;
    max_form_t val;
    mf_zero(&val);
    stk[sp].id = root; stk[sp].stage = 0u; sp++;
    while (sp > 0u) {
        eval_lv_frame_t *f = &stk[sp - 1u];
        level_rec_t lv;
        if (!view_level(v, f->id, &lv)) return SBIR_INCONCLUSIVE;
        if (f->stage == 0u) {
            if (*budget == 0u) return SBIR_INCONCLUSIVE;
            (*budget)--;
            if (lv.tag == SBIR_LVL_ZERO) {
                mf_zero(&val);
                sp--;
            } else if (lv.tag == SBIR_LVL_PARAM) {
                uint32_t k;
                int bit = -1;
                for (k = 0u; k < nparams; ++k) {
                    if (params[k] == lv.a) { bit = (int)k; break; }
                }
                if (bit >= 0 && ((pos_mask >> (uint32_t)bit) & 1u) == 0u) {
                    mf_zero(&val);
                } else {
                    val.const_min = (bit >= 0) ? 1u : 0u;
                    val.len = 1u;
                    val.pid[0] = lv.a;
                    val.off[0] = (bit >= 0) ? 1u : 0u;
                }
                sp--;
            } else if (lv.tag == SBIR_LVL_SUCC) {
                f->stage = 1u;
                if (sp >= SBIR_LVL_STK_CAP) return SBIR_INCONCLUSIVE;
                stk[sp].id = lv.a; stk[sp].stage = 0u; sp++;
            } else if (lv.tag == SBIR_LVL_MAX) {
                f->stage = 1u;
                if (sp >= SBIR_LVL_STK_CAP) return SBIR_INCONCLUSIVE;
                stk[sp].id = lv.a; stk[sp].stage = 0u; sp++;
            } else if (lv.tag == SBIR_LVL_IMAX) {
                f->stage = 1u;
                if (sp >= SBIR_LVL_STK_CAP) return SBIR_INCONCLUSIVE;
                stk[sp].id = lv.b; stk[sp].stage = 0u; sp++;
            } else {
                return SBIR_INCONCLUSIVE;
            }
        } else if (f->stage == 1u) {
            if (lv.tag == SBIR_LVL_SUCC) {
                if (!mf_succ(&val)) return SBIR_INCONCLUSIVE;
                sp--;
            } else if (lv.tag == SBIR_LVL_MAX) {
                f->left = val;
                f->stage = 2u;
                if (sp >= SBIR_LVL_STK_CAP) return SBIR_INCONCLUSIVE;
                stk[sp].id = lv.b; stk[sp].stage = 0u; sp++;
            } else if (lv.tag == SBIR_LVL_IMAX) {
                if (mf_is_zero(&val)) {
                    mf_zero(&val);
                    sp--;
                } else {
                    f->left = val;
                    f->stage = 2u;
                    if (sp >= SBIR_LVL_STK_CAP) return SBIR_INCONCLUSIVE;
                    stk[sp].id = lv.a; stk[sp].stage = 0u; sp++;
                }
            }
        } else {
            max_form_t combined;
            if (!mf_max(&f->left, &val, &combined)) return SBIR_INCONCLUSIVE;
            val = combined;
            sp--;
        }
    }
    *out = val;
    return SBIR_ACCEPT;
}

sbir_verdict_t sbir_level_eq(const sbir_view_t *v, uint32_t a, uint32_t b, int *out_eq) {
    uint32_t budget = v->level_budget;
    uint32_t params[MAX_IMAX_PARAMS];
    uint32_t nparams = 0u;
    uint32_t branches, mask;
    if (a == b) { *out_eq = 1; return SBIR_ACCEPT; }
    if (collect_imax_rhs_params(v, a, 0u, params, &nparams, &budget) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
    if (collect_imax_rhs_params(v, b, 0u, params, &nparams, &budget) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
    branches = 1u << nparams;
    for (mask = 0u; mask < branches; ++mask) {
        max_form_t fa, fb;
        if (eval_level_branch(v, a, params, nparams, mask, &budget, &fa) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
        if (eval_level_branch(v, b, params, nparams, mask, &budget, &fb) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
        if (!mf_eq(&fa, &fb)) { *out_eq = 0; return SBIR_ACCEPT; }
    }
    *out_eq = 1;
    return SBIR_ACCEPT;
}

sbir_verdict_t sbir_level_is_zero(const sbir_view_t *v, uint32_t a, int *out_zero) {
    uint32_t budget = v->level_budget;
    uint32_t params[MAX_IMAX_PARAMS];
    uint32_t nparams = 0u;
    uint32_t branches, mask;
    if (collect_imax_rhs_params(v, a, 0u, params, &nparams, &budget) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
    branches = 1u << nparams;
    for (mask = 0u; mask < branches; ++mask) {
        max_form_t fa;
        if (eval_level_branch(v, a, params, nparams, mask, &budget, &fa) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
        if (!mf_is_zero(&fa)) { *out_zero = 0; return SBIR_ACCEPT; }
    }
    *out_zero = 1;
    return SBIR_ACCEPT;
}

sbir_verdict_t sbir_level_eq_imax(const sbir_view_t *v, uint32_t w, uint32_t u, uint32_t v_lv, int *out_eq) {
    uint32_t budget = v->level_budget;
    uint32_t params[MAX_IMAX_PARAMS];
    uint32_t nparams = 0u;
    uint32_t branches, mask;
    if (collect_imax_rhs_params(v, w, 0u, params, &nparams, &budget) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
    if (collect_imax_rhs_params(v, u, 0u, params, &nparams, &budget) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
    if (collect_imax_rhs_params(v, v_lv, 1u, params, &nparams, &budget) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
    branches = 1u << nparams;
    for (mask = 0u; mask < branches; ++mask) {
        max_form_t fw, fv, fu, rhs;
        if (eval_level_branch(v, w, params, nparams, mask, &budget, &fw) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
        if (eval_level_branch(v, v_lv, params, nparams, mask, &budget, &fv) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
        if (mf_is_zero(&fv)) {
            mf_zero(&rhs);
        } else {
            if (eval_level_branch(v, u, params, nparams, mask, &budget, &fu) != SBIR_ACCEPT) return SBIR_INCONCLUSIVE;
            if (!mf_max(&fu, &fv, &rhs)) return SBIR_INCONCLUSIVE;
        }
        if (!mf_eq(&fw, &rhs)) { *out_eq = 0; return SBIR_ACCEPT; }
    }
    *out_eq = 1;
    return SBIR_ACCEPT;
}

/* =========================================================================
 * Exact Binary / Dyadic VM (`E_EVAL`)
 * ========================================================================= */

static void bs_mask_top(sbir_bitstring_t *bs) {
    uint32_t rem = bs->bit_len % 32u;
    if (rem != 0u && bs->words > 0u) {
        bs->w[bs->words - 1u] &= (1u << rem) - 1u;
    }
}

static int bs_clmul(const sbir_bitstring_t *a, const sbir_bitstring_t *b, sbir_bitstring_t *out) {
    uint32_t i, bit_a, j;
    uint64_t words64 = ((uint64_t)a->bit_len + 31ull) / 32ull;
    uint64_t max_w = (uint64_t)(sizeof(out->w) / sizeof(out->w[0]));
    if (a->bit_len != b->bit_len || a->words != b->words || (uint64_t)a->words != words64 || words64 > max_w) return 0;
    out->bit_len = a->bit_len;
    out->words = a->words;
    for (i = 0u; i < out->words; ++i) out->w[i] = 0u;
    for (bit_a = 0u; bit_a < a->bit_len; ++bit_a) {
        uint32_t ws, bs;
        if (((a->w[bit_a / 32u] >> (bit_a % 32u)) & 1u) == 0u) continue;
        ws = bit_a / 32u;
        bs = bit_a % 32u;
        for (j = 0u; j < b->words; ++j) {
            uint32_t dst = j + ws;
            uint32_t bw;
            if (dst >= out->words) break;
            bw = b->w[j];
            out->w[dst] ^= (bw << bs);
            if (bs != 0u && dst + 1u < out->words) {
                out->w[dst + 1u] ^= (bw >> (32u - bs));
            }
        }
    }
    bs_mask_top(out);
    return 1;
}

static sbir_verdict_t load_nat_node(const sbir_view_t *v, uint32_t nid, sbir_bignat_t *out, uint32_t *out_code) {
    node_rec_t n;
    uint32_t k;
    if (!view_node(v, nid, &n)) { *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT; }
    if (n.tag != SBIR_NODE_LIT_NAT) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
    if (n.b > v->max_limbs || n.b > SBIR_MAX_LIMBS_CAP) { *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE; }
    out->len = n.b;
    for (k = 0u; k < n.b; ++k) {
        if (!view_limb(v, n.a + k, &out->w[k])) { *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT; }
    }
    sbir_bignat_norm(out);
    return SBIR_ACCEPT;
}

static sbir_verdict_t check_e_eval(const sbir_view_t *v, sbir_workspace_t *ws, const step_rec_t *st, uint32_t *out_code) {
    uint32_t lhs_id = st->r[0], rhs_id = st->r[1], engine_id = st->r[2];
    uint32_t pc_start = st->r[3], pc_len = st->r[4], step_limit = st->r[5];
    node_rec_t lhs, rn;
    uint32_t i, lpc;
    int eng_ok = 0;

    if (!view_node(v, lhs_id, &lhs) || !view_node(v, rhs_id, &rn)) {
        *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT;
    }
    if (lhs.lbv != 0u || step_limit == 0u || step_limit > v->step_budget) {
        *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
    }
    /* Errata 2 (spec §3.5): E_EVAL certifies "program evaluates to literal
       rhs"; lhs must be the same literal as rhs (nothing binds it to the program). */
    {
        int same = 0;
        if (nodes_struct_eq(v, lhs_id, rhs_id, &same) != SBIR_ACCEPT) {
            *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE;
        }
        if (!same) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
    }
    for (i = 0u; i < sec_count(v, SBIR_SEC_ENGINE_TABLE); ++i) {
        size_t o = sec_off(v, SBIR_SEC_ENGINE_TABLE) + (size_t)i * 16u;
        uint32_t eid = sbir_rd_u32(v->bytes, o);
        uint32_t exact = sbir_rd_u32(v->bytes, o + 4u);
        uint32_t max_op = sbir_rd_u32(v->bytes, o + 8u);
        if (eid == engine_id && eid == SBIR_ENGINE_EXACT_VM_V1 && exact == 1u && pc_len <= max_op) {
            eng_ok = 1; break;
        }
    }
    if (!eng_ok) { *out_code = SBIR_CODE_UNKNOWN_RULE; return SBIR_REJECT; }
    if (pc_len == 0u || pc_start > sec_count(v, SBIR_SEC_VM_CODE)
        || pc_len > sec_count(v, SBIR_SEC_VM_CODE) - pc_start) {
        *out_code = SBIR_CODE_VM_BAD_PROG; return SBIR_REJECT;
    }
    if (pc_len > SBIR_VM_MAX_REGS) {
        *out_code = SBIR_CODE_VM_REG_LIMIT; return SBIR_INCONCLUSIVE;
    }

    for (lpc = 0u; lpc < pc_len; ++lpc) {
        size_t io;
        uint16_t op, vflags;
        uint32_t dst, s0, s1;
        sbir_vm_val_t *out;
        if (lpc + 1u > step_limit) { *out_code = SBIR_CODE_STEP_BUDGET; return SBIR_INCONCLUSIVE; }
        io = sec_off(v, SBIR_SEC_VM_CODE) + (size_t)(pc_start + lpc) * 16u;
        op = sbir_rd_u16(v->bytes, io);
        vflags = sbir_rd_u16(v->bytes, io + 2u);
        dst = sbir_rd_u32(v->bytes, io + 4u);
        s0 = sbir_rd_u32(v->bytes, io + 8u);
        s1 = sbir_rd_u32(v->bytes, io + 12u);
        if (vflags != 0u || dst != lpc) { *out_code = SBIR_CODE_VM_BAD_PROG; return SBIR_REJECT; }
        out = &ws->regs[lpc];

        if (op == SBIR_VM_LOAD_NAT || op == SBIR_VM_LOAD_NEG) {
            uint32_t k, top_limb = 0u;
            if (s0 > sec_count(v, SBIR_SEC_LIMBS) || s1 > sec_count(v, SBIR_SEC_LIMBS) - s0) {
                *out_code = SBIR_CODE_VM_BAD_PROG; return SBIR_REJECT;
            }
            if (s1 > v->max_limbs) { *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE; }
            if (s1 > 0u && (!view_limb(v, s0 + s1 - 1u, &top_limb) || top_limb == 0u)) {
                *out_code = SBIR_CODE_VM_BAD_PROG; return SBIR_REJECT;
            }
            out->tag = SBIR_TAG_INT;
            out->ival.neg = (op == SBIR_VM_LOAD_NEG) ? 1u : 0u;
            out->ival.mag.len = s1;
            for (k = 0u; k < s1; ++k) (void)view_limb(v, s0 + k, &out->ival.mag.w[k]);
            sbir_bignat_norm(&out->ival.mag);
            if (op == SBIR_VM_LOAD_NEG && out->ival.mag.len == 0u) {
                *out_code = SBIR_CODE_VM_BAD_PROG; return SBIR_REJECT;
            }
        } else if (op == SBIR_VM_LOAD_BS) {
            size_t bo;
            uint32_t blen, woff, words, k;
            uint64_t words64;
            if (s0 >= sec_count(v, SBIR_SEC_BITSTRINGS)) { *out_code = SBIR_CODE_VM_BAD_PROG; return SBIR_REJECT; }
            bo = sec_off(v, SBIR_SEC_BITSTRINGS) + (size_t)s0 * 16u;
            blen = sbir_rd_u32(v->bytes, bo);
            woff = sbir_rd_u32(v->bytes, bo + 4u);
            words64 = ((uint64_t)blen + 31ull) / 32ull;
            if (words64 > (uint64_t)v->max_limbs) { *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE; }
            words = (uint32_t)words64;
            if (woff > sec_count(v, SBIR_SEC_LIMBS) || words > sec_count(v, SBIR_SEC_LIMBS) - woff) {
                *out_code = SBIR_CODE_VM_BAD_PROG; return SBIR_REJECT;
            }
            out->tag = SBIR_TAG_BITS;
            out->bsval.bit_len = blen;
            out->bsval.words = words;
            for (k = 0u; k < words; ++k) (void)view_limb(v, woff + k, &out->bsval.w[k]);
            bs_mask_top(&out->bsval);
        } else if (op == SBIR_VM_LOAD_DYADIC) {
            size_t dyo;
            uint32_t moff, mlen, eoff, elen, k;
            if (s0 >= sec_count(v, SBIR_SEC_DYADICS)) { *out_code = SBIR_CODE_VM_BAD_PROG; return SBIR_REJECT; }
            dyo = sec_off(v, SBIR_SEC_DYADICS) + (size_t)s0 * 32u;
            mlen = sbir_rd_u32(v->bytes, dyo + 8u);
            elen = sbir_rd_u32(v->bytes, dyo + 20u);
            if (mlen > v->max_limbs || elen > v->max_limbs) { *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE; }
            moff = sbir_rd_u32(v->bytes, dyo + 4u);
            eoff = sbir_rd_u32(v->bytes, dyo + 16u);
            out->tag = SBIR_TAG_DY;
            out->dyval.m.neg = v->bytes[dyo];
            out->dyval.m.mag.len = mlen;
            for (k = 0u; k < mlen; ++k) (void)view_limb(v, moff + k, &out->dyval.m.mag.w[k]);
            out->dyval.m_exp = sbir_rd_i32(v->bytes, dyo + 12u);
            out->dyval.err.len = elen;
            for (k = 0u; k < elen; ++k) (void)view_limb(v, eoff + k, &out->dyval.err.w[k]);
            out->dyval.err_exp = sbir_rd_i32(v->bytes, dyo + 24u);
        } else if (op >= SBIR_VM_INT_ADD && op <= SBIR_VM_INT_LE) {
            if (s0 >= lpc || s1 >= lpc || ws->regs[s0].tag != SBIR_TAG_INT || ws->regs[s1].tag != SBIR_TAG_INT) {
                *out_code = SBIR_CODE_VM_TYPE_MISMATCH; return SBIR_REJECT;
            }
            if (op == SBIR_VM_INT_ADD) {
                out->tag = SBIR_TAG_INT;
                if (!bigint_add(&ws->regs[s0].ival, &ws->regs[s1].ival, v->max_limbs, &out->ival)) {
                    *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE;
                }
            } else if (op == SBIR_VM_INT_SUB) {
                out->tag = SBIR_TAG_INT;
                if (!bigint_sub(&ws->regs[s0].ival, &ws->regs[s1].ival, v->max_limbs, &out->ival)) {
                    *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE;
                }
            } else if (op == SBIR_VM_INT_MUL) {
                out->tag = SBIR_TAG_INT;
                if (!bigint_mul(&ws->regs[s0].ival, &ws->regs[s1].ival, v->max_limbs, &out->ival)) {
                    *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE;
                }
            } else if (op == SBIR_VM_INT_EQ || op == SBIR_VM_INT_LT || op == SBIR_VM_INT_LE) {
                int c = bigint_cmp(&ws->regs[s0].ival, &ws->regs[s1].ival);
                out->tag = SBIR_TAG_BOOL;
                out->bval = (op == SBIR_VM_INT_EQ) ? (c == 0) : (op == SBIR_VM_INT_LT) ? (c < 0) : (c <= 0);
            } else {
                *out_code = SBIR_CODE_UNKNOWN_RULE; return SBIR_INCONCLUSIVE;
            }
        } else if (op == SBIR_VM_BV_CLMUL) {
            if (s0 >= lpc || s1 >= lpc || ws->regs[s0].tag != SBIR_TAG_BITS || ws->regs[s1].tag != SBIR_TAG_BITS) {
                *out_code = SBIR_CODE_VM_TYPE_MISMATCH; return SBIR_REJECT;
            }
            out->tag = SBIR_TAG_BITS;
            if (!bs_clmul(&ws->regs[s0].bsval, &ws->regs[s1].bsval, &out->bsval)) {
                *out_code = SBIR_CODE_VM_TYPE_MISMATCH; return SBIR_REJECT;
            }
        } else if (op == SBIR_VM_BV_EQ) {
            uint32_t k;
            int eq = 1;
            if (s0 >= lpc || s1 >= lpc || ws->regs[s0].tag != SBIR_TAG_BITS || ws->regs[s1].tag != SBIR_TAG_BITS) {
                *out_code = SBIR_CODE_VM_TYPE_MISMATCH; return SBIR_REJECT;
            }
            if (ws->regs[s0].bsval.bit_len != ws->regs[s1].bsval.bit_len) {
                *out_code = SBIR_CODE_VM_TYPE_MISMATCH; return SBIR_REJECT;
            }
            for (k = 0u; k < ws->regs[s0].bsval.words; ++k) {
                if (ws->regs[s0].bsval.w[k] != ws->regs[s1].bsval.w[k]) { eq = 0; break; }
            }
            out->tag = SBIR_TAG_BOOL;
            out->bval = (uint8_t)eq;
        } else if (op >= SBIR_VM_DY_ADD && op <= SBIR_VM_DY_CONTAINS_ZERO) {
            if (s0 >= lpc || ws->regs[s0].tag != SBIR_TAG_DY) {
                *out_code = SBIR_CODE_VM_TYPE_MISMATCH; return SBIR_REJECT;
            }
            if (op == SBIR_VM_DY_ADD || op == SBIR_VM_DY_SUB || op == SBIR_VM_DY_MUL) {
                int ok = 0;
                if (s1 >= lpc || ws->regs[s1].tag != SBIR_TAG_DY) {
                    *out_code = SBIR_CODE_VM_TYPE_MISMATCH; return SBIR_REJECT;
                }
                out->tag = SBIR_TAG_DY;
                ok = (op == SBIR_VM_DY_ADD) ? sbir_dy_add(&ws->regs[s0].dyval, &ws->regs[s1].dyval, v->max_limbs, &out->dyval)
                   : (op == SBIR_VM_DY_SUB) ? sbir_dy_sub(&ws->regs[s0].dyval, &ws->regs[s1].dyval, v->max_limbs, &out->dyval)
                                            : sbir_dy_mul(&ws->regs[s0].dyval, &ws->regs[s1].dyval, v->max_limbs, &out->dyval);
                if (!ok) { *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE; }
            } else if (op == SBIR_VM_DY_SQR) {
                out->tag = SBIR_TAG_DY;
                if (!sbir_dy_mul(&ws->regs[s0].dyval, &ws->regs[s0].dyval, v->max_limbs, &out->dyval)) {
                    *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE;
                }
            } else if (op == SBIR_VM_DY_NEG) {
                out->tag = SBIR_TAG_DY;
                out->dyval = ws->regs[s0].dyval;
                if (out->dyval.m.mag.len > 0u) out->dyval.m.neg ^= 1u;
            } else if (op == SBIR_VM_DY_LT || op == SBIR_VM_DY_LE) {
                int res = 0, ok = 0;
                if (s1 >= lpc || ws->regs[s1].tag != SBIR_TAG_DY) {
                    *out_code = SBIR_CODE_VM_TYPE_MISMATCH; return SBIR_REJECT;
                }
                ok = (op == SBIR_VM_DY_LT)
                    ? sbir_dy_lt(&ws->regs[s0].dyval, &ws->regs[s1].dyval, v->max_limbs, &res)
                    : sbir_dy_le(&ws->regs[s0].dyval, &ws->regs[s1].dyval, v->max_limbs, &res);
                if (!ok) { *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE; }
                out->tag = SBIR_TAG_BOOL;
                out->bval = (uint8_t)res;
            } else if (op == SBIR_VM_DY_STRICT_POS) {
                int res = 0;
                if (!sbir_dy_strict_pos(&ws->regs[s0].dyval, v->max_limbs, &res)) {
                    *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE;
                }
                out->tag = SBIR_TAG_BOOL;
                out->bval = (uint8_t)res;
            } else if (op == SBIR_VM_DY_CONTAINS_ZERO) {
                int res = 0;
                if (!sbir_dy_contains_zero(&ws->regs[s0].dyval, v->max_limbs, &res)) {
                    *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE;
                }
                out->tag = SBIR_TAG_BOOL;
                out->bval = (uint8_t)res;
            }
        } else if (op == SBIR_VM_BOOL_NOT) {
            if (s0 >= lpc || ws->regs[s0].tag != SBIR_TAG_BOOL) {
                *out_code = SBIR_CODE_VM_TYPE_MISMATCH; return SBIR_REJECT;
            }
            out->tag = SBIR_TAG_BOOL;
            out->bval = ws->regs[s0].bval ? 0u : 1u;
        } else if (op == SBIR_VM_BOOL_AND || op == SBIR_VM_BOOL_OR) {
            if (s0 >= lpc || s1 >= lpc || ws->regs[s0].tag != SBIR_TAG_BOOL || ws->regs[s1].tag != SBIR_TAG_BOOL) {
                *out_code = SBIR_CODE_VM_TYPE_MISMATCH; return SBIR_REJECT;
            }
            out->tag = SBIR_TAG_BOOL;
            out->bval = (op == SBIR_VM_BOOL_AND) ? (ws->regs[s0].bval && ws->regs[s1].bval)
                                                 : (ws->regs[s0].bval || ws->regs[s1].bval);
        } else if ((op >= 13u && op <= 16u) || (op >= 20u && op <= 27u)) {
            if (s0 >= lpc || ((op != 23u && op != 24u && op != 25u) && s1 >= lpc)) {
                *out_code = SBIR_CODE_VM_BAD_PROG; return SBIR_REJECT;
            }
            *out_code = SBIR_CODE_UNKNOWN_RULE; return SBIR_INCONCLUSIVE;
        } else {
            *out_code = SBIR_CODE_VM_BAD_PROG; return SBIR_REJECT;
        }
    }

    /* Match final register against rhs_id */
    {
        const sbir_vm_val_t *fin = &ws->regs[pc_len - 1u];
        if (rn.tag == SBIR_NODE_LIT_NAT) {
            sbir_verdict_t lv = load_nat_node(v, rhs_id, &ws->nat_a, out_code);
            if (lv != SBIR_ACCEPT) return lv;
            if (fin->tag == SBIR_TAG_BOOL) {
                sbir_bignat_t exp;
                sbir_bignat_zero(&exp);
                if (fin->bval) { exp.len = 1u; exp.w[0] = 1u; }
                if (sbir_bignat_cmp(&exp, &ws->nat_a) == 0) return SBIR_ACCEPT;
            } else if (fin->tag == SBIR_TAG_INT && fin->ival.neg == 0u) {
                if (sbir_bignat_cmp(&fin->ival.mag, &ws->nat_a) == 0) return SBIR_ACCEPT;
            }
        }
    }
    *out_code = SBIR_CODE_VM_VAL_MISMATCH;
    return SBIR_REJECT;
}

/* =========================================================================
 * Proof Step Checking (All SBIR v1 Rules)
 * ========================================================================= */

static sbir_verdict_t require_premise(
    const sbir_view_t *v, uint32_t cur_idx, uint32_t cur_level,
    uint32_t prem_idx, uint8_t exp_kind, step_rec_t *out, uint32_t *out_code
) {
    if (prem_idx >= cur_idx) { *out_code = SBIR_CODE_STRATUM_ORDER; return SBIR_REJECT; }
    if (!view_step(v, prem_idx, out)) { *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT; }
    if (out->level >= cur_level) { *out_code = SBIR_CODE_STRATUM_ORDER; return SBIR_REJECT; }
    if (out->kind != exp_kind) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
    return SBIR_ACCEPT;
}

static sbir_verdict_t unwind_app(const sbir_view_t *v, uint32_t node, uint32_t *head, uint32_t args[64], uint32_t *nargs, uint32_t *out_code) {
    uint32_t rev[64];
    uint32_t cnt = 0u, cur = node, i;
    while (1) {
        node_rec_t n;
        if (!view_node(v, cur, &n)) { *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT; }
        if (n.tag == SBIR_NODE_APP) {
            if (cnt >= 64u) { *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE; }
            rev[cnt++] = n.b;
            cur = n.a;
        } else {
            *head = cur;
            *nargs = cnt;
            for (i = 0u; i < cnt; ++i) args[i] = rev[cnt - 1u - i];
            return SBIR_ACCEPT;
        }
    }
}

static sbir_verdict_t check_rec_ctor_levels(const sbir_view_t *v, const dep_rec_t *rec, const node_rec_t *rn, const node_rec_t *mn, uint32_t *out_code) {
    uint32_t ind_id = rec->aux0;
    dep_rec_t ind;
    uint32_t large = 0u;
    uint32_t k;
    if (!view_dep(v, ind_id, &ind)) { *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT; }
    large = (ind.flags & SBIR_DEP_FLAG_ALLOWS_LARGE_ELIM) ? 1u : 0u;
    if (rn->c != (uint32_t)ind.num_uparams + large || mn->c != (uint32_t)ind.num_uparams) {
        *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
    }
    for (k = 0u; k < (uint32_t)ind.num_uparams; ++k) {
        uint32_t lr = 0u, lc = 0u;
        int eq = 0;
        if (!view_list_elem(v, rn->b + large + k, &lr) || !view_list_elem(v, mn->b + k, &lc)) {
            *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT;
        }
        if (sbir_level_eq(v, lr, lc, &eq) != SBIR_ACCEPT) { *out_code = SBIR_CODE_LEVEL_BUDGET; return SBIR_INCONCLUSIVE; }
        if (!eq) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
    }
    return SBIR_ACCEPT;
}

static sbir_verdict_t check_step(const sbir_view_t *v, sbir_workspace_t *ws, uint32_t idx, const step_rec_t *st, uint32_t *out_code) {
    *out_code = SBIR_CODE_OK;

    if (st->kind == SBIR_KIND_TYPING) {
        node_rec_t term, ty;
        if (!view_node(v, st->r[0], &term) || !view_node(v, st->r[1], &ty)) {
            *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT;
        }
        if (st->rule == SBIR_T_SORT) {
            level_rec_t lvt;
            int eq = 0;
            if (term.tag != SBIR_NODE_SORT || ty.tag != SBIR_NODE_SORT) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            if (!view_level(v, ty.a, &lvt) || lvt.tag != SBIR_LVL_SUCC) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            if (levels_struct_eq(v, lvt.a, term.a, &eq) != SBIR_ACCEPT) { *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE; }
            if (!eq) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            return SBIR_ACCEPT;
        } else if (st->rule == SBIR_T_BVAR) {
            uint32_t cur_ctx = st->ctx_id, k;
            ctx_rec_t cr;
            int ok = 0;
            if (term.tag != SBIR_NODE_BVAR || cur_ctx == SBIR_NONE_U32) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            for (k = 0u; k < term.a; ++k) {
                if (!view_ctx(v, cur_ctx, &cr) || cr.parent == SBIR_NONE_U32) {
                    *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
                }
                cur_ctx = cr.parent;
            }
            if (!view_ctx(v, cur_ctx, &cr)) { *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT; }
            if (check_shift(v, cr.ty_node, term.a + 1u, 0u, st->r[1], &ok) != SBIR_ACCEPT) {
                *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE;
            }
            if (!ok) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            return SBIR_ACCEPT;
        } else if (st->rule == SBIR_T_CONST) {
            dep_rec_t dep;
            if (term.tag != SBIR_NODE_CONST || !view_dep(v, term.a, &dep)) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            if (term.c != (uint32_t)dep.num_uparams) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            if (dep.num_uparams == 0u && st->r[2] == SBIR_NONE_U32) {
                int eq = 0;
                if (nodes_struct_eq(v, st->r[1], dep.ty_node, &eq) != SBIR_ACCEPT) { *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE; }
                if (!eq) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            } else {
                step_rec_t si;
                int eq0 = 0, eq3 = 0;
                sbir_verdict_t rv = require_premise(v, idx, st->level, st->r[2], SBIR_KIND_SUBST, &si, out_code);
                if (rv != SBIR_ACCEPT) return rv;
                if (si.rule != SBIR_S_LEVEL_INST || si.r[1] != term.b || si.r[2] != term.c) {
                    *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
                }
                if (nodes_struct_eq(v, si.r[0], dep.ty_node, &eq0) != SBIR_ACCEPT
                    || nodes_struct_eq(v, si.r[3], st->r[1], &eq3) != SBIR_ACCEPT) {
                    *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE;
                }
                if (!eq0 || !eq3) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            }
            return SBIR_ACCEPT;
        } else if (st->rule == SBIR_T_APP) {
            step_rec_t tf, ta, ssub;
            node_rec_t fty;
            int eqf = 0, eq_arg = 0, eqd = 0, eqc = 0, eq_sub = 0, eqr = 0;
            sbir_verdict_t rv;
            if (term.tag != SBIR_NODE_APP) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            rv = require_premise(v, idx, st->level, st->r[2], SBIR_KIND_TYPING, &tf, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            rv = require_premise(v, idx, st->level, st->r[3], SBIR_KIND_TYPING, &ta, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            rv = require_premise(v, idx, st->level, st->r[4], SBIR_KIND_SUBST, &ssub, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (tf.ctx_id != st->ctx_id || ta.ctx_id != st->ctx_id || ssub.rule != SBIR_S_INST) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            if (!view_node(v, tf.r[1], &fty) || fty.tag != SBIR_NODE_PI) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            if (nodes_struct_eq(v, tf.r[0], term.a, &eqf) != SBIR_ACCEPT
                || nodes_struct_eq(v, ta.r[0], term.b, &eq_arg) != SBIR_ACCEPT
                || nodes_struct_eq(v, ta.r[1], fty.a, &eqd) != SBIR_ACCEPT
                || nodes_struct_eq(v, ssub.r[0], fty.b, &eqc) != SBIR_ACCEPT
                || nodes_struct_eq(v, ssub.r[1], term.b, &eq_sub) != SBIR_ACCEPT
                || nodes_struct_eq(v, ssub.r[2], st->r[1], &eqr) != SBIR_ACCEPT) {
                *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE;
            }
            if (!eqf || !eq_arg || !eqd || !eqc || !eq_sub || !eqr) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            return SBIR_ACCEPT;
        } else if (st->rule == SBIR_T_LAM) {
            step_rec_t td, tb;
            node_rec_t ds;
            ctx_rec_t cc;
            int eq1 = 0, eq2 = 0, eq3 = 0, eq4 = 0;
            sbir_verdict_t rv;
            if (term.tag != SBIR_NODE_LAM || ty.tag != SBIR_NODE_PI) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            rv = require_premise(v, idx, st->level, st->r[2], SBIR_KIND_TYPING, &td, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            rv = require_premise(v, idx, st->level, st->r[3], SBIR_KIND_TYPING, &tb, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (td.ctx_id != st->ctx_id || !view_node(v, td.r[1], &ds) || ds.tag != SBIR_NODE_SORT) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            if (!view_ctx(v, tb.ctx_id, &cc) || cc.parent != st->ctx_id || cc.val_node != SBIR_NONE_U32) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            if (nodes_struct_eq(v, td.r[0], term.a, &eq1) != SBIR_ACCEPT
                || nodes_struct_eq(v, cc.ty_node, term.a, &eq2) != SBIR_ACCEPT
                || nodes_struct_eq(v, tb.r[0], term.b, &eq3) != SBIR_ACCEPT
                || nodes_struct_eq(v, ty.a, term.a, &eq4) != SBIR_ACCEPT) {
                *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE;
            }
            if (!eq1 || !eq2 || !eq3 || !eq4) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            eq1 = 0;
            if (nodes_struct_eq(v, ty.b, tb.r[1], &eq1) != SBIR_ACCEPT) { *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE; }
            if (!eq1) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            return SBIR_ACCEPT;
        } else if (st->rule == SBIR_T_PI) {
            step_rec_t td, tc;
            node_rec_t su, sv;
            ctx_rec_t cc;
            int eq1 = 0, eq2 = 0, eq3 = 0, eq_im = 0;
            sbir_verdict_t rv;
            if (term.tag != SBIR_NODE_PI || ty.tag != SBIR_NODE_SORT) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            rv = require_premise(v, idx, st->level, st->r[2], SBIR_KIND_TYPING, &td, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            rv = require_premise(v, idx, st->level, st->r[3], SBIR_KIND_TYPING, &tc, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (td.ctx_id != st->ctx_id || !view_node(v, td.r[1], &su) || su.tag != SBIR_NODE_SORT
                || !view_node(v, tc.r[1], &sv) || sv.tag != SBIR_NODE_SORT) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            if (!view_ctx(v, tc.ctx_id, &cc) || cc.parent != st->ctx_id || cc.val_node != SBIR_NONE_U32) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            if (nodes_struct_eq(v, td.r[0], term.a, &eq1) != SBIR_ACCEPT
                || nodes_struct_eq(v, cc.ty_node, term.a, &eq2) != SBIR_ACCEPT
                || nodes_struct_eq(v, tc.r[0], term.b, &eq3) != SBIR_ACCEPT) {
                *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE;
            }
            if (!eq1 || !eq2 || !eq3) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            if (sbir_level_eq_imax(v, ty.a, su.a, sv.a, &eq_im) != SBIR_ACCEPT) {
                *out_code = SBIR_CODE_LEVEL_BUDGET; return SBIR_INCONCLUSIVE;
            }
            if (!eq_im) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            return SBIR_ACCEPT;
        } else if (st->rule == SBIR_T_CONV) {
            step_rec_t te, tt2, ceq;
            node_rec_t s2;
            int eq1 = 0, eq2 = 0, eq3 = 0, eq4 = 0;
            sbir_verdict_t rv;
            rv = require_premise(v, idx, st->level, st->r[2], SBIR_KIND_TYPING, &te, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            rv = require_premise(v, idx, st->level, st->r[3], SBIR_KIND_TYPING, &tt2, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            rv = require_premise(v, idx, st->level, st->r[4], SBIR_KIND_CONV, &ceq, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (te.ctx_id != st->ctx_id || tt2.ctx_id != st->ctx_id || ceq.ctx_id != st->ctx_id
                || !view_node(v, tt2.r[1], &s2) || s2.tag != SBIR_NODE_SORT) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            if (nodes_struct_eq(v, te.r[0], st->r[0], &eq1) != SBIR_ACCEPT
                || nodes_struct_eq(v, tt2.r[0], st->r[1], &eq2) != SBIR_ACCEPT
                || nodes_struct_eq(v, ceq.r[0], te.r[1], &eq3) != SBIR_ACCEPT
                || nodes_struct_eq(v, ceq.r[1], st->r[1], &eq4) != SBIR_ACCEPT) {
                *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE;
            }
            if (!eq1 || !eq2 || !eq3 || !eq4) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            return SBIR_ACCEPT;
        } else if (st->rule == SBIR_T_PROJ_PROOF) {
            dep_rec_t ind, ctor;
            uint32_t ctor_id = 0u, head = 0u, nargs = 0u, args[64];
            step_rec_t ts, tfp;
            node_rec_t hn, fps;
            int eq1 = 0, isz = 0;
            sbir_verdict_t rv;
            if (term.tag != SBIR_NODE_PROJ || !view_dep(v, term.a, &ind)) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            if (ind.kind != SBIR_DEP_INDUCTIVE || ind.aux2 != 1u || (ind.flags & SBIR_DEP_FLAG_IS_PROP_IND) == 0u) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            if (!view_list_elem(v, ind.spec_off, &ctor_id) || !view_dep(v, ctor_id, &ctor) || term.b >= ctor.aux2) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            rv = require_premise(v, idx, st->level, st->r[2], SBIR_KIND_TYPING, &ts, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (ts.ctx_id != st->ctx_id) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            if (nodes_struct_eq(v, ts.r[0], term.c, &eq1) != SBIR_ACCEPT) { *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE; }
            if (!eq1) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            rv = unwind_app(v, ts.r[1], &head, args, &nargs, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (!view_node(v, head, &hn) || hn.tag != SBIR_NODE_CONST || hn.a != term.a || nargs != ind.aux0) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            rv = require_premise(v, idx, st->level, st->r[3], SBIR_KIND_TYPING, &tfp, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (tfp.ctx_id != st->ctx_id) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            eq1 = 0;
            if (nodes_struct_eq(v, tfp.r[0], st->r[1], &eq1) != SBIR_ACCEPT) { *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE; }
            if (!eq1 || !view_node(v, tfp.r[1], &fps) || fps.tag != SBIR_NODE_SORT) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            if (sbir_level_is_zero(v, fps.a, &isz) != SBIR_ACCEPT) { *out_code = SBIR_CODE_LEVEL_BUDGET; return SBIR_INCONCLUSIVE; }
            if (!isz) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            {
                uint32_t cur = ctor.ty_node;
                uint32_t j, dep_needed = 0u, list_off = st->r[4], list_len = st->r[5], k;
                for (j = 0u; j < ind.aux0; ++j) {
                    node_rec_t pn;
                    if (!view_node(v, cur, &pn)) { *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT; }
                    if (pn.tag != SBIR_NODE_PI) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
                    cur = pn.b;
                }
                for (j = 0u; j < term.b; ++j) {
                    node_rec_t pn, bdy;
                    if (!view_node(v, cur, &pn)) { *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT; }
                    if (pn.tag != SBIR_NODE_PI) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
                    if (!view_node(v, pn.b, &bdy)) { *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT; }
                    if (bdy.lbv > 0u) dep_needed++;
                    cur = pn.b;
                }
                if (list_off > sec_count(v, SBIR_SEC_LISTS) || list_len > sec_count(v, SBIR_SEC_LISTS) - list_off) {
                    *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT;
                }
                if (list_len != dep_needed) {
                    *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
                }
                for (k = 0u; k < list_len; ++k) {
                    uint32_t prem_step_id = 0u;
                    step_rec_t dp;
                    node_rec_t ds;
                    int disz = 0;
                    if (!view_list_elem(v, list_off + k, &prem_step_id)) { *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT; }
                    rv = require_premise(v, idx, st->level, prem_step_id, SBIR_KIND_TYPING, &dp, out_code);
                    if (rv != SBIR_ACCEPT) return rv;
                    if (dp.ctx_id != st->ctx_id || !view_node(v, dp.r[1], &ds) || ds.tag != SBIR_NODE_SORT) {
                        *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
                    }
                    if (sbir_level_is_zero(v, ds.a, &disz) != SBIR_ACCEPT) { *out_code = SBIR_CODE_LEVEL_BUDGET; return SBIR_INCONCLUSIVE; }
                    if (!disz) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
                }
            }
            return SBIR_ACCEPT;
        } else if (st->rule == SBIR_T_LIT_NAT) {
            if (term.tag != SBIR_NODE_LIT_NAT || !is_builtin_const(v, st->r[1], SBIR_BUILTIN_NAT)) { /* errata 1 */
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            return SBIR_ACCEPT;
        } else if (st->rule == SBIR_T_LIT_BITSTRING) {
            /* errata 1: head must be the BitString builtin, and bit_len must match
               the LitNat argument (as in the Rust checker). */
            size_t bo;
            uint32_t bit_len;
            node_rec_t arg;
            sbir_bignat_t want;
            sbir_verdict_t lv;
            if (term.tag != SBIR_NODE_LIT_BITSTRING || ty.tag != SBIR_NODE_APP
                || !is_builtin_const(v, ty.a, SBIR_BUILTIN_BITSTRING)
                || term.a >= sec_count(v, SBIR_SEC_BITSTRINGS)
                || !view_node(v, ty.b, &arg) || arg.tag != SBIR_NODE_LIT_NAT) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            bo = sec_off(v, SBIR_SEC_BITSTRINGS) + (size_t)term.a * 16u;
            bit_len = sbir_rd_u32(v->bytes, bo);
            lv = load_nat_node(v, ty.b, &want, out_code);
            if (lv != SBIR_ACCEPT) return lv;
            if (!((want.len == 0u && bit_len == 0u) || (want.len == 1u && want.w[0] == bit_len))) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            return SBIR_ACCEPT;
        } else if (st->rule == SBIR_T_LIT_DYADIC) {
            if (term.tag != SBIR_NODE_LIT_DYADIC || !is_builtin_const(v, st->r[1], SBIR_BUILTIN_DYADIC)) { /* errata 1 */
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            return SBIR_ACCEPT;
        } else {
            *out_code = SBIR_CODE_UNKNOWN_RULE; return SBIR_REJECT;
        }
    } else if (st->kind == SBIR_KIND_WHNF) {
        uint32_t lhs_id = st->r[0], rhs_id = st->r[1];
        if (st->rule == SBIR_W_BETA) {
            node_rec_t ln, fn;
            step_rec_t ss;
            int eq0 = 0, eq1 = 0, eq2 = 0;
            sbir_verdict_t rv;
            if (!view_node(v, lhs_id, &ln) || ln.tag != SBIR_NODE_APP
                || !view_node(v, ln.a, &fn) || fn.tag != SBIR_NODE_LAM) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            rv = require_premise(v, idx, st->level, st->r[2], SBIR_KIND_SUBST, &ss, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (ss.rule != SBIR_S_INST) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            if (nodes_struct_eq(v, ss.r[0], fn.b, &eq0) != SBIR_ACCEPT
                || nodes_struct_eq(v, ss.r[1], ln.b, &eq1) != SBIR_ACCEPT
                || nodes_struct_eq(v, ss.r[2], rhs_id, &eq2) != SBIR_ACCEPT) {
                *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE;
            }
            if (!eq0 || !eq1 || !eq2) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            return SBIR_ACCEPT;
        } else if (st->rule == SBIR_W_NAT_OP) {
            uint32_t op = st->r[2], head = 0u, nargs = 0u, args[64];
            sbir_verdict_t rv = unwind_app(v, lhs_id, &head, args, &nargs, out_code);
            sbir_bignat_t expected;
            if (rv != SBIR_ACCEPT) return rv;
            /* errata 1: the applied function must be the builtin for `op` */
            if (op < 1u || op > 15u) { *out_code = SBIR_CODE_UNKNOWN_RULE; return SBIR_REJECT; }
            if (!is_builtin_const(v, head, SBIR_BUILTIN_NAT_OP_BASE + op)) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            rv = load_nat_node(v, rhs_id, &expected, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (op == SBIR_NAT_OP_LOG2) {
                sbir_bignat_t res;
                uint32_t bl;
                if (nargs != 1u) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
                rv = load_nat_node(v, args[0], &ws->nat_a, out_code);
                if (rv != SBIR_ACCEPT) return rv;
                bl = bignat_bit_len(&ws->nat_a);
                sbir_bignat_zero(&res);
                if (bl > 1u) { res.len = 1u; res.w[0] = bl - 1u; }
                if (sbir_bignat_cmp(&res, &expected) != 0) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
                return SBIR_ACCEPT;
            }
            if (nargs != 2u) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            rv = load_nat_node(v, args[0], &ws->nat_a, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            rv = load_nat_node(v, args[1], &ws->nat_b, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            sbir_bignat_zero(&ws->nat_q);
            if (op == SBIR_NAT_OP_ADD) {
                if (!sbir_bignat_add(&ws->nat_a, &ws->nat_b, v->max_limbs, &ws->nat_q)) { *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE; }
            } else if (op == SBIR_NAT_OP_SUB) {
                sbir_bignat_sub_trunc(&ws->nat_a, &ws->nat_b, &ws->nat_q);
            } else if (op == SBIR_NAT_OP_MUL) {
                if (!sbir_bignat_mul(&ws->nat_a, &ws->nat_b, v->max_limbs, &ws->nat_q)) { *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE; }
            } else if (op == SBIR_NAT_OP_DIV) {
                if (!sbir_bignat_div_rem(&ws->nat_a, &ws->nat_b, v->max_limbs, &ws->nat_q, &ws->nat_r)) { *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE; }
            } else if (op == SBIR_NAT_OP_MOD) {
                if (!sbir_bignat_div_rem(&ws->nat_a, &ws->nat_b, v->max_limbs, &ws->nat_r, &ws->nat_q)) { *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE; }
            } else if (op == SBIR_NAT_OP_GCD) {
                if (!bignat_gcd(&ws->nat_a, &ws->nat_b, v->max_limbs, &ws->nat_q)) { *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE; }
            } else if (op == SBIR_NAT_OP_BEQ) {
                if (sbir_bignat_cmp(&ws->nat_a, &ws->nat_b) == 0) { ws->nat_q.len = 1u; ws->nat_q.w[0] = 1u; }
            } else if (op == SBIR_NAT_OP_BLE) {
                if (sbir_bignat_cmp(&ws->nat_a, &ws->nat_b) <= 0) { ws->nat_q.len = 1u; ws->nat_q.w[0] = 1u; }
            } else if (op == SBIR_NAT_OP_POW) {
                if (ws->nat_b.len > 1u) { *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE; }
                if (!bignat_pow_u32(&ws->nat_a, (ws->nat_b.len == 1u) ? ws->nat_b.w[0] : 0u, v->max_limbs, &ws->nat_q)) {
                    *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE;
                }
            } else if (op == SBIR_NAT_OP_SHL) {
                if (ws->nat_b.len > 1u) { *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE; }
                if (!sbir_bignat_shl(&ws->nat_a, (ws->nat_b.len == 1u) ? ws->nat_b.w[0] : 0u, v->max_limbs, &ws->nat_q)) {
                    *out_code = SBIR_CODE_LIMB_OVERFLOW; return SBIR_INCONCLUSIVE;
                }
            } else if (op == SBIR_NAT_OP_SHR) {
                uint32_t s = (ws->nat_b.len == 0u) ? 0u : (ws->nat_b.len == 1u) ? ws->nat_b.w[0] : UINT32_MAX;
                sbir_bignat_shr(&ws->nat_a, s, &ws->nat_q);
            } else if (op == SBIR_NAT_OP_LAND || op == SBIR_NAT_OP_LOR || op == SBIR_NAT_OP_XOR) {
                uint32_t n = (ws->nat_a.len > ws->nat_b.len) ? ws->nat_a.len : ws->nat_b.len, k;
                ws->nat_q.len = n;
                for (k = 0u; k < n; ++k) {
                    uint32_t av = (k < ws->nat_a.len) ? ws->nat_a.w[k] : 0u;
                    uint32_t bv = (k < ws->nat_b.len) ? ws->nat_b.w[k] : 0u;
                    ws->nat_q.w[k] = (op == SBIR_NAT_OP_LAND) ? (av & bv) : (op == SBIR_NAT_OP_LOR) ? (av | bv) : (av ^ bv);
                }
                sbir_bignat_norm(&ws->nat_q);
            } else {
                *out_code = SBIR_CODE_UNKNOWN_RULE; return SBIR_REJECT;
            }
            if (sbir_bignat_cmp(&ws->nat_q, &expected) != 0) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            return SBIR_ACCEPT;
        } else if (st->rule == SBIR_W_IOTA_IDX) {
            uint32_t rec_head = 0u, sp_n = 0u, sp_args[64], maj_head = 0u, maj_n = 0u, maj_args[64];
            uint32_t ret_head = 0u, ret_n = 0u, ret_args[64], rhs_head = 0u, rhs_n = 0u, rhs_args[64];
            node_rec_t rn, mn, rhn;
            dep_rec_t rec, ctor;
            uint32_t np, ni, num_minors = 0u, num_motives = 0u, exp_sp, p, idx_start, cur_ty, chain_off, chain_len, k, minor;
            uint64_t exp_sp64, idx_start64;
            int eq_ret = 0, eq_mh = 0;
            sbir_verdict_t rv = unwind_app(v, lhs_id, &rec_head, sp_args, &sp_n, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (!view_node(v, rec_head, &rn) || rn.tag != SBIR_NODE_CONST || !view_dep(v, rn.a, &rec) || rec.kind != SBIR_DEP_REC) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            np = rec.aux1; ni = rec.aux2;
            if (ni == 0u || !view_list_elem(v, rec.spec_off, &num_minors) || !view_list_elem(v, rec.spec_off + 1u, &num_motives)) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            idx_start64 = (uint64_t)np + (uint64_t)num_motives + (uint64_t)num_minors;
            exp_sp64 = idx_start64 + (uint64_t)ni + 1ull;
            if (exp_sp64 > 64ull) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            idx_start = (uint32_t)idx_start64;
            exp_sp = (uint32_t)exp_sp64;
            if (sp_n != exp_sp) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            rv = unwind_app(v, sp_args[exp_sp - 1u], &maj_head, maj_args, &maj_n, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (!view_node(v, maj_head, &mn) || !view_dep(v, st->r[3], &ctor)
                || mn.tag != SBIR_NODE_CONST || mn.a != st->r[3] || ctor.kind != SBIR_DEP_CTOR
                || ctor.aux0 != rec.aux0 || ctor.aux1 != st->r[2]
                || (uint64_t)np + (uint64_t)ctor.aux2 != (uint64_t)maj_n) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            for (p = 0u; p < np; ++p) {
                int eq = 0;
                if (nodes_struct_eq(v, sp_args[p], maj_args[p], &eq) != SBIR_ACCEPT) { *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE; }
                if (!eq) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            }
            rv = check_rec_ctor_levels(v, &rec, &rn, &mn, out_code);
            if (rv != SBIR_ACCEPT) return rv;

            if (ctor.num_uparams == 0u) {
                if (st->r[7] != SBIR_NONE_U32) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
                cur_ty = ctor.ty_node;
            } else {
                step_rec_t sl;
                int eq_sl = 0;
                rv = require_premise(v, idx, st->level, st->r[7], SBIR_KIND_SUBST, &sl, out_code);
                if (rv != SBIR_ACCEPT) return rv;
                if (sl.rule != SBIR_S_LEVEL_INST || sl.r[1] != mn.b || sl.r[2] != mn.c) {
                    *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
                }
                if (nodes_struct_eq(v, sl.r[0], ctor.ty_node, &eq_sl) != SBIR_ACCEPT) { *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE; }
                if (!eq_sl) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
                cur_ty = sl.r[3];
            }

            chain_off = st->r[5];
            chain_len = st->r[6];
            if (chain_off > sec_count(v, SBIR_SEC_LISTS) || chain_len > sec_count(v, SBIR_SEC_LISTS) - chain_off) {
                *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT;
            }
            if (chain_len != maj_n) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            for (k = 0u; k < chain_len; ++k) {
                node_rec_t pi;
                uint32_t s_id = 0u;
                step_rec_t sub;
                int eq0 = 0, eq1 = 0;
                if (!view_node(v, cur_ty, &pi)) { *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT; }
                if (pi.tag != SBIR_NODE_PI) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
                if (!view_list_elem(v, chain_off + k, &s_id)) { *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT; }
                rv = require_premise(v, idx, st->level, s_id, SBIR_KIND_SUBST, &sub, out_code);
                if (rv != SBIR_ACCEPT) return rv;
                if (sub.rule != SBIR_S_INST) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
                if (nodes_struct_eq(v, sub.r[0], pi.b, &eq0) != SBIR_ACCEPT
                    || nodes_struct_eq(v, sub.r[1], maj_args[k], &eq1) != SBIR_ACCEPT) {
                    *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE;
                }
                if (!eq0 || !eq1) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
                cur_ty = sub.r[2];
            }
            if (nodes_struct_eq(v, cur_ty, st->r[4], &eq_ret) != SBIR_ACCEPT) { *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE; }
            if (!eq_ret) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }

            rv = unwind_app(v, cur_ty, &ret_head, ret_args, &ret_n, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (!view_node(v, ret_head, &rhn)) { *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT; }
            if (rhn.tag != SBIR_NODE_CONST || rhn.a != rec.aux0 || rhn.c != mn.c || ret_n != np + ni) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            for (k = 0u; k < (uint32_t)mn.c; ++k) {
                uint32_t la = 0u, lb = 0u;
                int eq_lv = 0;
                if (!view_list_elem(v, rhn.b + k, &la) || !view_list_elem(v, mn.b + k, &lb)) {
                    *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT;
                }
                if (sbir_level_eq(v, la, lb, &eq_lv) != SBIR_ACCEPT) { *out_code = SBIR_CODE_LEVEL_BUDGET; return SBIR_INCONCLUSIVE; }
                if (!eq_lv) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            }
            for (p = 0u; p < np; ++p) {
                int eq_p = 0;
                if (nodes_struct_eq(v, ret_args[p], sp_args[p], &eq_p) != SBIR_ACCEPT) { *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE; }
                if (!eq_p) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            }
            for (k = 0u; k < ni; ++k) {
                int eq_j = 0;
                if (nodes_struct_eq(v, ret_args[np + k], sp_args[idx_start + k], &eq_j) != SBIR_ACCEPT) { *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE; }
                if (!eq_j) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            }

            if (ctor.aux1 >= num_minors) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            minor = sp_args[np + num_motives + ctor.aux1];
            rv = unwind_app(v, rhs_id, &rhs_head, rhs_args, &rhs_n, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (nodes_struct_eq(v, rhs_head, minor, &eq_mh) != SBIR_ACCEPT) { *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE; }
            if (!eq_mh || rhs_n != ctor.aux2) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            for (k = 0u; k < ctor.aux2; ++k) {
                int eq_f = 0;
                if (nodes_struct_eq(v, rhs_args[k], maj_args[np + k], &eq_f) != SBIR_ACCEPT) { *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE; }
                if (!eq_f) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            }
            return SBIR_ACCEPT;
        } else {
            *out_code = SBIR_CODE_UNKNOWN_RULE; return SBIR_REJECT;
        }
    } else if (st->kind == SBIR_KIND_CONV) {
        uint32_t lhs_id = st->r[0], rhs_id = st->r[1];
        if (st->rule == SBIR_C_REFL) {
            int eq = 0;
            if (nodes_struct_eq(v, lhs_id, rhs_id, &eq) != SBIR_ACCEPT) { *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE; }
            if (!eq) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            return SBIR_ACCEPT;
        } else if (st->rule == SBIR_C_SYM) {
            step_rec_t p;
            int eq1 = 0, eq2 = 0;
            sbir_verdict_t rv = require_premise(v, idx, st->level, st->r[2], SBIR_KIND_CONV, &p, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (p.ctx_id != st->ctx_id) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            if (nodes_struct_eq(v, p.r[0], rhs_id, &eq1) != SBIR_ACCEPT
                || nodes_struct_eq(v, p.r[1], lhs_id, &eq2) != SBIR_ACCEPT) {
                *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE;
            }
            if (!eq1 || !eq2) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            return SBIR_ACCEPT;
        } else if (st->rule == SBIR_C_TRANS) {
            step_rec_t p1, p2;
            int eq1 = 0, eq2 = 0, eq3 = 0;
            sbir_verdict_t rv = require_premise(v, idx, st->level, st->r[2], SBIR_KIND_CONV, &p1, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            rv = require_premise(v, idx, st->level, st->r[3], SBIR_KIND_CONV, &p2, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (p1.ctx_id != st->ctx_id || p2.ctx_id != st->ctx_id) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            if (nodes_struct_eq(v, p1.r[0], lhs_id, &eq1) != SBIR_ACCEPT
                || nodes_struct_eq(v, p1.r[1], p2.r[0], &eq2) != SBIR_ACCEPT
                || nodes_struct_eq(v, p2.r[1], rhs_id, &eq3) != SBIR_ACCEPT) {
                *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE;
            }
            if (!eq1 || !eq2 || !eq3) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            return SBIR_ACCEPT;
        } else if (st->rule == SBIR_C_PROOF_IRREL) {
            step_rec_t t1, t2, tp;
            node_rec_t ps;
            int eq1 = 0, eq2 = 0, eq3 = 0, eq4 = 0, eq5 = 0, isz = 0;
            sbir_verdict_t rv;
            rv = require_premise(v, idx, st->level, st->r[2], SBIR_KIND_TYPING, &t1, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            rv = require_premise(v, idx, st->level, st->r[3], SBIR_KIND_TYPING, &t2, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            rv = require_premise(v, idx, st->level, st->r[4], SBIR_KIND_TYPING, &tp, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (t1.ctx_id != st->ctx_id || t2.ctx_id != st->ctx_id || tp.ctx_id != st->ctx_id) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            if (nodes_struct_eq(v, t1.r[0], lhs_id, &eq1) != SBIR_ACCEPT
                || nodes_struct_eq(v, t2.r[0], rhs_id, &eq2) != SBIR_ACCEPT
                || nodes_struct_eq(v, t1.r[1], t2.r[1], &eq3) != SBIR_ACCEPT
                || nodes_struct_eq(v, tp.r[0], t1.r[1], &eq4) != SBIR_ACCEPT) {
                *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE;
            }
            eq5 = eq1 && eq2 && eq3 && eq4;
            if (!eq5 || !view_node(v, tp.r[1], &ps) || ps.tag != SBIR_NODE_SORT) {
                *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
            }
            if (sbir_level_is_zero(v, ps.a, &isz) != SBIR_ACCEPT) { *out_code = SBIR_CODE_LEVEL_BUDGET; return SBIR_INCONCLUSIVE; }
            if (!isz) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            return SBIR_ACCEPT;
        } else if (st->rule == SBIR_C_EVAL) {
            step_rec_t ev;
            int eq0 = 0, eq1 = 0;
            sbir_verdict_t rv = require_premise(v, idx, st->level, st->r[2], SBIR_KIND_EVAL, &ev, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (nodes_struct_eq(v, ev.r[0], lhs_id, &eq0) != SBIR_ACCEPT
                || nodes_struct_eq(v, ev.r[1], rhs_id, &eq1) != SBIR_ACCEPT) {
                *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE;
            }
            if (!eq0 || !eq1) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            return SBIR_ACCEPT;
        } else {
            *out_code = SBIR_CODE_UNKNOWN_RULE; return SBIR_REJECT;
        }
    } else if (st->kind == SBIR_KIND_SUBST) {
        int ok = 0;
        if (st->rule == SBIR_S_INST) {
            if (check_subst(v, st->r[0], st->r[1], st->r[2], &ok) != SBIR_ACCEPT) {
                *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE;
            }
            if (!ok) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            return SBIR_ACCEPT;
        } else if (st->rule == SBIR_S_LEVEL_INST) {
            if (check_level_inst_node(v, st->r[0], st->r[1], st->r[2], st->r[3], &ok) != SBIR_ACCEPT) {
                *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE;
            }
            if (!ok) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            return SBIR_ACCEPT;
        } else {
            *out_code = SBIR_CODE_UNKNOWN_RULE; return SBIR_REJECT;
        }
    } else if (st->kind == SBIR_KIND_EVAL) {
        if (st->rule != SBIR_E_EVAL) { *out_code = SBIR_CODE_UNKNOWN_RULE; return SBIR_REJECT; }
        return check_e_eval(v, ws, st, out_code);
    } else if (st->kind == SBIR_KIND_DECL) {
        dep_rec_t dep;
        step_rec_t tty, tval;
        node_rec_t sn;
        int eq0 = 0;
        sbir_verdict_t rv;
        if (st->rule != SBIR_D_DECL) { *out_code = SBIR_CODE_UNKNOWN_RULE; return SBIR_REJECT; }
        if (!view_dep(v, st->r[0], &dep)) { *out_code = SBIR_CODE_BAD_REF; return SBIR_REJECT; }
        rv = require_premise(v, idx, st->level, st->r[1], SBIR_KIND_TYPING, &tty, out_code);
        if (rv != SBIR_ACCEPT) return rv;
        if (tty.ctx_id != SBIR_NONE_U32) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
        if (nodes_struct_eq(v, tty.r[0], dep.ty_node, &eq0) != SBIR_ACCEPT) { *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE; }
        if (!eq0 || !view_node(v, tty.r[1], &sn) || sn.tag != SBIR_NODE_SORT) {
            *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT;
        }
        if (dep.val_node != SBIR_NONE_U32) {
            int eq1 = 0, eq2 = 0;
            rv = require_premise(v, idx, st->level, st->r[2], SBIR_KIND_TYPING, &tval, out_code);
            if (rv != SBIR_ACCEPT) return rv;
            if (tval.ctx_id != SBIR_NONE_U32) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
            if (nodes_struct_eq(v, tval.r[0], dep.val_node, &eq1) != SBIR_ACCEPT
                || nodes_struct_eq(v, tval.r[1], dep.ty_node, &eq2) != SBIR_ACCEPT) {
                *out_code = SBIR_CODE_DEPTH_LIMIT; return SBIR_INCONCLUSIVE;
            }
            if (!eq1 || !eq2) { *out_code = SBIR_CODE_PREMISE_MISMATCH; return SBIR_REJECT; }
        }
        return SBIR_ACCEPT;
    }

    *out_code = SBIR_CODE_UNKNOWN_RULE;
    return SBIR_REJECT;
}

void sbir_check_buffer(const uint8_t *buf, size_t len, sbir_workspace_t *ws, sbir_result_t *out) {
    sbir_view_t view;
    uint32_t code = 0u, loc = 0u, i, step_cnt;
    sbir_verdict_t v;

    mem_zero((uint8_t *)out, sizeof(*out));
    v = sbir_parse_view(buf, len, &view, &code, &loc);
    if (v != SBIR_ACCEPT) {
        out->verdict = v;
        out->code = code;
        out->loc = loc;
        return;
    }
    mem_cpy(out->merkle_root, view.core_merkle_root, 32u);

    for (i = 0u; i < sec_count(&view, SBIR_SEC_DEPS); ++i) {
        dep_rec_t d;
        if (!view_dep(&view, i, &d) || (d.flags & SBIR_DEP_FLAG_FORBIDDEN_AXIOM) != 0u) {
            out->verdict = SBIR_REJECT;
            out->code = SBIR_CODE_FORBIDDEN_AXIOM;
            out->loc = i;
            return;
        }
    }

    {
        uint32_t bad = 0u, nb = 0u;
        if (!validate_builtins(&view, &bad, &nb)) {
            out->verdict = SBIR_REJECT;
            out->code = SBIR_CODE_BAD_BUILTIN;
            out->loc = bad;
            return;
        }
    }

    step_cnt = sec_count(&view, SBIR_SEC_STEPS);
    for (i = 0u; i < step_cnt; ++i) {
        step_rec_t st;
        if (!view_step(&view, i, &st)) {
            out->verdict = SBIR_REJECT;
            out->code = SBIR_CODE_BAD_REF;
            out->loc = i;
            return;
        }
        v = check_step(&view, ws, i, &st, &code);
        if (v != SBIR_ACCEPT) {
            out->verdict = v;
            out->code = code;
            out->loc = i;
            return;
        }
    }
    out->verdict = SBIR_ACCEPT;
    out->code = SBIR_CODE_OK;
    out->steps_checked = step_cnt;
}
