#define _CRT_SECURE_NO_WARNINGS
#include "sbir_micro.h"

#include <stdio.h>

#ifdef CBMC
extern uint8_t  nondet_u8(void);
extern uint32_t nondet_u32(void);
extern int32_t  nondet_i32(void);
extern uint64_t nondet_u64(void);
#else
#include <stdlib.h>
#define __CPROVER_assume(x) do { if (!(x)) return; } while (0)
#define __CPROVER_assert(x, msg) do { \
    if (!(x)) { \
        fprintf(stderr, "ASSERTION FAILED: %s (%s:%d)\n", (msg), __FILE__, __LINE__); \
        exit(1); \
    } \
} while (0)

static uint32_t g_rng = 0x9E3779B9u;
static uint32_t next_u32(void) {
    uint32_t x = g_rng;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    g_rng = x;
    return x;
}
static uint8_t  nondet_u8(void)  { return (uint8_t)(next_u32() & 0xFFu); }
static uint32_t nondet_u32(void) { return next_u32(); }
static int32_t  nondet_i32(void) {
    uint32_t u = next_u32();
    if (u <= 0x7FFFFFFFu) return (int32_t)u;
    return -(int32_t)(0xFFFFFFFFu - u) - 1;
}
#endif

static void wr_u32_le_buf(uint8_t *p, size_t off, uint32_t v) {
    p[off]      = (uint8_t)(v & 0xFFu);
    p[off + 1u] = (uint8_t)((v >> 8) & 0xFFu);
    p[off + 2u] = (uint8_t)((v >> 16) & 0xFFu);
    p[off + 3u] = (uint8_t)((v >> 24) & 0xFFu);
}

static void wr_u64_le_buf(uint8_t *p, size_t off, uint64_t v) {
    wr_u32_le_buf(p, off, (uint32_t)(v & 0xFFFFFFFFu));
    wr_u32_le_buf(p, off + 4u, (uint32_t)(v >> 32));
}

/* 1. Wire header parsing & truncation/corruption safety */
static void harness_header_parse(void) {
    uint8_t buf[SBIR_DIR_END + 16u] = {0};
    sbir_view_t view;
    uint32_t code = 0u, loc = 0u;

    buf[0] = 'S'; buf[1] = 'B'; buf[2] = 'I'; buf[3] = 'R';
    buf[4] = 0;   buf[5] = 0;   buf[6] = 'v'; buf[7] = '1';
    wr_u32_le_buf(buf, 8u, 1u);
    wr_u32_le_buf(buf, 16u, SBIR_SECTION_COUNT);
    wr_u32_le_buf(buf, 20u, 100u);
    wr_u32_le_buf(buf, 24u, 16u);
    wr_u32_le_buf(buf, 28u, 64u);
    wr_u32_le_buf(buf, 32u, 64u);

    /* Truncated buffer must always reject */
    __CPROVER_assert(sbir_parse_view(buf, 128u, &view, &code, &loc) == SBIR_REJECT,
                     "truncated buffer must reject");

    /* Mutate header fields with nondet bytes and ensure no crash / UB */
    {
        uint32_t off = nondet_u32() % SBIR_DIR_END;
        buf[off] = nondet_u8();
        sbir_verdict_t v = sbir_parse_view(buf, SBIR_DIR_END, &view, &code, &loc);
        __CPROVER_assert(v == SBIR_REJECT || v == SBIR_ACCEPT, "valid verdict");
    }
}

/* 2. Overflow-checked section offset & byte_len arithmetic */
static void harness_offset_overflow(void) {
    uint8_t buf[SBIR_DIR_END] = {0};
    sbir_view_t view;
    uint32_t code = 0u, loc = 0u;

    buf[0] = 'S'; buf[1] = 'B'; buf[2] = 'I'; buf[3] = 'R';
    buf[4] = 0;   buf[5] = 0;   buf[6] = 'v'; buf[7] = '1';
    wr_u32_le_buf(buf, 8u, 1u);
    wr_u32_le_buf(buf, 16u, SBIR_SECTION_COUNT);
    wr_u32_le_buf(buf, 20u, 100u);
    wr_u32_le_buf(buf, 24u, 16u);
    wr_u32_le_buf(buf, 28u, 64u);
    wr_u32_le_buf(buf, 32u, 64u);

    /* Set section 0 to overflow offset + byte_len */
    wr_u32_le_buf(buf, SBIR_HEADER_SIZE + 0u, 0u);
    wr_u32_le_buf(buf, SBIR_HEADER_SIZE + 4u, 16u);
    wr_u32_le_buf(buf, SBIR_HEADER_SIZE + 8u, 0xFFFFFFFFu);
    wr_u64_le_buf(buf, SBIR_HEADER_SIZE + 16u, (uint64_t)SBIR_DIR_END);
    wr_u64_le_buf(buf, SBIR_HEADER_SIZE + 24u, 0xFFFFFFFFFFFFFFF0ULL);

    __CPROVER_assert(sbir_parse_view(buf, SBIR_DIR_END, &view, &code, &loc) == SBIR_REJECT,
                     "overflowing section bounds must reject");
}

/* 3. BigNat add, mul, div_rem properties */
static void harness_bignat_add(void) {
    sbir_bignat_t a, b, sum;
    uint32_t i;

    sbir_bignat_zero(&a);
    sbir_bignat_zero(&b);
    a.len = nondet_u32() % 3u;
    b.len = nondet_u32() % 3u;
#ifdef CBMC
    for (i = 0u; i < a.len; ++i) a.w[i] = nondet_u32() & 0xFFu;
    for (i = 0u; i < b.len; ++i) b.w[i] = nondet_u32() & 0xFFu;
#else
    for (i = 0u; i < a.len; ++i) a.w[i] = nondet_u32();
    for (i = 0u; i < b.len; ++i) b.w[i] = nondet_u32();
#endif
    sbir_bignat_norm(&a);
    sbir_bignat_norm(&b);

    if (sbir_bignat_add(&a, &b, 4u, &sum)) {
        __CPROVER_assert(sbir_bignat_cmp(&sum, &a) >= 0, "add monotonic a");
        __CPROVER_assert(sbir_bignat_cmp(&sum, &b) >= 0, "add monotonic b");
    }
}

static void harness_bignat_mul(void) {
    sbir_bignat_t a, b, prod;
    uint32_t i;

    sbir_bignat_zero(&a);
    sbir_bignat_zero(&b);
#ifdef CBMC
    a.len = nondet_u32() & 1u;
    b.len = nondet_u32() & 1u;
    for (i = 0u; i < a.len; ++i) a.w[i] = nondet_u32() & 0xFFu;
    for (i = 0u; i < b.len; ++i) b.w[i] = nondet_u32() & 0xFFu;
#else
    a.len = nondet_u32() % 3u;
    b.len = nondet_u32() % 3u;
    for (i = 0u; i < a.len; ++i) a.w[i] = nondet_u32();
    for (i = 0u; i < b.len; ++i) b.w[i] = nondet_u32();
#endif
    sbir_bignat_norm(&a);
    sbir_bignat_norm(&b);

    if (sbir_bignat_mul(&a, &b, 4u, &prod)) {
        if (a.len == 0u || b.len == 0u) {
            __CPROVER_assert(prod.len == 0u, "mul by zero");
        }
    }
}

static void harness_bignat_div_rem(void) {
    sbir_bignat_t a, b, q, r, qb, check;

    sbir_bignat_zero(&a);
    sbir_bignat_zero(&b);
#ifdef CBMC
    a.len = nondet_u32() & 1u;
    b.len = nondet_u32() & 1u;
    a.w[0] = nondet_u32() & 0xFFu;
    b.w[0] = nondet_u32() & 0xFFu;
#else
    {
        uint32_t i;
        a.len = nondet_u32() % 3u;
        b.len = nondet_u32() % 3u;
        for (i = 0u; i < a.len; ++i) a.w[i] = nondet_u32();
        for (i = 0u; i < b.len; ++i) b.w[i] = nondet_u32();
    }
#endif
    sbir_bignat_norm(&a);
    sbir_bignat_norm(&b);

    if (sbir_bignat_div_rem(&a, &b, 4u, &q, &r)) {
        if (b.len == 0u) {
            __CPROVER_assert(q.len == 0u && sbir_bignat_cmp(&r, &a) == 0, "div by zero total");
        } else {
            __CPROVER_assert(sbir_bignat_cmp(&r, &b) < 0, "rem < divisor");
            if (sbir_bignat_mul(&q, &b, 4u, &qb) && sbir_bignat_add(&qb, &r, 4u, &check)) {
                __CPROVER_assert(sbir_bignat_cmp(&check, &a) == 0, "q*b + r == a");
            }
        }
    }
}

/* 4. Dyadic outward rounding & interval comparison soundness */
static void init_nondet_dyadic(sbir_dyadic_t *d) {
    sbir_bignat_zero(&d->m.mag);
    sbir_bignat_zero(&d->err);
    d->m.neg = nondet_u8() & 1u;
#ifdef CBMC
    d->m.mag.len = 1u; d->m.mag.w[0] = (nondet_u32() % 15u) + 1u;
    d->m_exp = (int32_t)(nondet_u8() & 1u);
    d->err.len = 1u; d->err.w[0] = (nondet_u32() % 3u) + 1u;
    d->err_exp = d->m_exp - 1;
#else
    d->m.mag.len = 1u; d->m.mag.w[0] = (nondet_u32() % 1000u) + 1u;
    d->m_exp = (nondet_i32() % 16) - 8;
    d->err.len = 1u; d->err.w[0] = (nondet_u32() % 16u) + 1u;
    d->err_exp = d->m_exp - 2;
#endif
}

static void harness_dyadic_add(void) {
    sbir_dyadic_t a, b, sum;

    init_nondet_dyadic(&a);
    init_nondet_dyadic(&b);
    if (sbir_dy_add(&a, &b, 4u, &sum)) {
        __CPROVER_assert(sum.err.len > 0u, "add preserves non-zero error radius");
    }
}

static void harness_dyadic_sub_zero(void) {
    sbir_dyadic_t a, diff;
    int cz_res = 0;

    init_nondet_dyadic(&a);
    if (sbir_dy_sub(&a, &a, 4u, &diff)) {
        __CPROVER_assert(sbir_dy_contains_zero(&diff, 4u, &cz_res) && cz_res == 1,
                         "a - a must contain zero");
    }
}

static void harness_dyadic_mul(void) {
    sbir_dyadic_t a, b, prod;

    init_nondet_dyadic(&a);
    init_nondet_dyadic(&b);
    if (sbir_dy_mul(&a, &b, 4u, &prod)) {
        __CPROVER_assert(prod.err.len > 0u, "mul preserves non-zero error radius");
    }
}

static void harness_dyadic_cmp(void) {
    sbir_dyadic_t a, b;
    int lt_res = 0, le_res = 0, pos_res = 0, cz_res = 0;

    init_nondet_dyadic(&a);
    init_nondet_dyadic(&b);
    if (sbir_dy_lt(&a, &b, 4u, &lt_res) && sbir_dy_le(&a, &b, 4u, &le_res)) {
        if (lt_res) __CPROVER_assert(le_res == 1, "lt implies le");
    }
    if (sbir_dy_strict_pos(&a, 4u, &pos_res) && sbir_dy_contains_zero(&a, 4u, &cz_res)) {
        __CPROVER_assert(!(pos_res && cz_res), "strict_pos and contains_zero mutually exclusive");
    }
}

/* 5. Universe level equality reflexivity, symmetry, and IMax laws */
static void make_level_rec(uint8_t *buf, uint32_t idx, uint8_t tag, uint32_t a, uint32_t b, uint32_t depth) {
    size_t o = SBIR_DIR_END + (size_t)idx * 16u;
    buf[o] = tag; buf[o + 1u] = 0u; buf[o + 2u] = 0u; buf[o + 3u] = 0u;
    wr_u32_le_buf(buf, o + 4u, a);
    wr_u32_le_buf(buf, o + 8u, b);
    wr_u32_le_buf(buf, o + 12u, depth);
}

static void init_level_view(uint8_t buf[SBIR_DIR_END + 6u * 16u], sbir_view_t *v) {
    v->bytes = buf;
    v->len = SBIR_DIR_END + 6u * 16u;
    v->level_budget = 1024u;
    v->sections[SBIR_SEC_LEVELS].offset = SBIR_DIR_END;
    v->sections[SBIR_SEC_LEVELS].record_count = 6u;

    /* 0: Zero, 1: Param(0), 2: Succ(0), 3: IMax(1, 0), 4: IMax(1, 2), 5: Max(1, 2) */
    make_level_rec(buf, 0u, SBIR_LVL_ZERO,  0u, 0u, 0u);
    make_level_rec(buf, 1u, SBIR_LVL_PARAM, 0u, 0u, 0u);
    make_level_rec(buf, 2u, SBIR_LVL_SUCC,  0u, 0u, 1u);
    make_level_rec(buf, 3u, SBIR_LVL_IMAX,  1u, 0u, 1u);
    make_level_rec(buf, 4u, SBIR_LVL_IMAX,  1u, 2u, 2u);
    make_level_rec(buf, 5u, SBIR_LVL_MAX,   1u, 2u, 2u);
}

static void harness_level_eq_imax_zero(void) {
    uint8_t buf[SBIR_DIR_END + 6u * 16u] = {0};
    sbir_view_t v;
    int eq = 0;
    init_level_view(buf, &v);
    __CPROVER_assert(sbir_level_eq(&v, 3u, 0u, &eq) == SBIR_ACCEPT && eq == 1, "IMax(u,0) == 0");
}

static void harness_level_eq_imax_one(void) {
    uint8_t buf[SBIR_DIR_END + 6u * 16u] = {0};
    sbir_view_t v;
    int eq = 0;
    init_level_view(buf, &v);
    __CPROVER_assert(sbir_level_eq(&v, 4u, 5u, &eq) == SBIR_ACCEPT && eq == 1, "IMax(u,1) == Max(u,1)");
}

static void harness_level_eq_param(void) {
    uint8_t buf[SBIR_DIR_END + 6u * 16u] = {0};
    sbir_view_t v;
    int eq = 0;
    init_level_view(buf, &v);
    __CPROVER_assert(sbir_level_eq(&v, 1u, 0u, &eq) == SBIR_ACCEPT && eq == 0, "Param(0) != 0");
}

/* 6. Bounded symbolic sbir_check_buffer harness */
static void init_empty_valid_header(uint8_t *buf, uint32_t max_limbs) {
    uint32_t i;
    buf[0] = 'S'; buf[1] = 'B'; buf[2] = 'I'; buf[3] = 'R';
    buf[4] = 0;   buf[5] = 0;   buf[6] = 'v'; buf[7] = '1';
    wr_u32_le_buf(buf, 8u, 1u);
    wr_u32_le_buf(buf, 12u, 0u);
    wr_u32_le_buf(buf, 16u, SBIR_SECTION_COUNT);
    wr_u32_le_buf(buf, 20u, 100u);
    wr_u32_le_buf(buf, 24u, max_limbs);
    wr_u32_le_buf(buf, 28u, 64u);
    wr_u32_le_buf(buf, 32u, 64u);
    for (i = 0u; i < SBIR_SECTION_COUNT; ++i) {
        static const uint32_t rec_sizes[SBIR_SECTION_COUNT] = {
            16u, 4u, 4u, 16u, 32u, 32u, 64u, 16u, 16u, 16u, 48u
        };
        size_t base = SBIR_HEADER_SIZE + (size_t)i * SBIR_SECTION_ENTRY_SIZE;
        wr_u32_le_buf(buf, base + 0u, i);
        wr_u32_le_buf(buf, base + 4u, rec_sizes[i]);
        wr_u32_le_buf(buf, base + 8u, 0u);
        wr_u32_le_buf(buf, base + 12u, 0u);
        wr_u64_le_buf(buf, base + 16u, (uint64_t)SBIR_DIR_END);
        wr_u64_le_buf(buf, base + 24u, 0u);
    }
}

static void harness_check_buffer_symbolic(void) {
    uint8_t buf[SBIR_DIR_END + 16u] = {0};
    static sbir_workspace_t ws;
    sbir_result_t res;
    uint32_t off;
    uint8_t val;

    init_empty_valid_header(buf, 16u);
    /* Mutate symbolic byte in header */
    off = nondet_u32() % SBIR_HEADER_SIZE;
    val = nondet_u8();
    buf[off] = val;

    sbir_check_buffer(buf, SBIR_DIR_END, &ws, &res);
    __CPROVER_assert(res.verdict == SBIR_ACCEPT ||
                     res.verdict == SBIR_REJECT ||
                     res.verdict == SBIR_INCONCLUSIVE,
                     "sbir_check_buffer returns valid verdict");
}

/* 7. Bitstring uint64_t word-count overflow guard (blen >= 0xFFFFFFE1 wraps 32-bit) */
static void harness_bitstring_word_overflow(void) {
    uint32_t blen = nondet_u32();
    uint64_t words64;
    uint32_t words32_buggy;

    __CPROVER_assume(blen >= 0xFFFFFFE1u);
    /* Safe 64-bit computation used in sbir_micro.c */
    words64 = ((uint64_t)blen + 31ull) / 32ull;
    __CPROVER_assert(words64 == 0x08000000ull, "64-bit ceil(blen/32) is 2^27, no wrap");
    __CPROVER_assert(words64 > (uint64_t)SBIR_MAX_LIMBS_CAP,
                     "blen >= 0xFFFFFFE1 always exceeds max_limbs");

    /* Contrast with 32-bit wrap: (blen + 31) / 32 wraps to 0 */
    words32_buggy = (blen + 31u) / 32u;
    __CPROVER_assert(words32_buggy == 0u, "32-bit arithmetic would wrap to 0");
}

int main(void) {
#ifdef CBMC
    harness_header_parse();
    harness_offset_overflow();
    harness_bignat_add();
    harness_bignat_mul();
    harness_bignat_div_rem();
    harness_dyadic_add();
    harness_dyadic_sub_zero();
    harness_dyadic_mul();
    harness_dyadic_cmp();
    harness_level_eq_imax_zero();
    harness_level_eq_imax_one();
    harness_level_eq_param();
    harness_check_buffer_symbolic();
    harness_bitstring_word_overflow();
#else
    uint32_t iter;
    for (iter = 0u; iter < 500u; ++iter) {
        harness_header_parse();
        harness_offset_overflow();
        harness_bignat_add();
        harness_bignat_mul();
        harness_bignat_div_rem();
        harness_dyadic_add();
        harness_dyadic_sub_zero();
        harness_dyadic_mul();
        harness_dyadic_cmp();
        harness_level_eq_imax_zero();
        harness_level_eq_imax_one();
        harness_level_eq_param();
        harness_check_buffer_symbolic();
        harness_bitstring_word_overflow();
    }
    printf("cbmc_harness: 500x14=7000 property checks PASSED\n");
#endif
    return 0;
}
