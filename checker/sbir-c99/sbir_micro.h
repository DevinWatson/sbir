#ifndef SBIR_MICRO_H
#define SBIR_MICRO_H

#include <stddef.h>
#include <stdint.h>

/*
 * sbir_micro.h — Strict ISO C99 CompCert-ready SBIR v1 micro-checker
 *
 * Design invariants:
 * - Pure ISO C99 (-std=c99 -Wall -Wextra -Werror -pedantic)
 * - ZERO floating-point types or operations
 * - ZERO dynamic memory allocation (no malloc/free/calloc/realloc)
 * - ZERO recursion (explicit bounded stacks for all DAG traversals)
 * - ZERO undefined behavior (checked overflow, shift bounds, byte-wise LE reads)
 */

#define SBIR_HEADER_SIZE        128u
#define SBIR_SECTION_COUNT      11u
#define SBIR_SECTION_ENTRY_SIZE 64u
#define SBIR_DIR_END            832u
#define SBIR_NONE_U32           0xFFFFFFFFu

#define SBIR_MAX_STEP_BUDGET    16777216u
#ifdef SBIR_BMC_SMALL_BOUNDS
#define SBIR_MAX_LIMBS_CAP      8u
#else
#define SBIR_MAX_LIMBS_CAP      4096u
#endif
#define SBIR_MAX_LEVEL_BUDGET   65536u
#define SBIR_MAX_CTX_DEPTH_CAP  4096u

#define SBIR_HEADER_FLAG_HAS_E_EVAL    (1u << 0)
#define SBIR_HEADER_FLAG_HAS_INDUCTIVE (1u << 1)
#define SBIR_HEADER_FLAGS_VALID_MASK   (SBIR_HEADER_FLAG_HAS_E_EVAL | SBIR_HEADER_FLAG_HAS_INDUCTIVE)

#define SBIR_SEC_LEVELS       0u
#define SBIR_SEC_LISTS        1u
#define SBIR_SEC_LIMBS        2u
#define SBIR_SEC_BITSTRINGS   3u
#define SBIR_SEC_DYADICS      4u
#define SBIR_SEC_NODES        5u
#define SBIR_SEC_DEPS         6u
#define SBIR_SEC_ENGINE_TABLE 7u
#define SBIR_SEC_VM_CODE      8u
#define SBIR_SEC_CONTEXTS     9u
#define SBIR_SEC_STEPS        10u

/* Level tags */
#define SBIR_LVL_ZERO  0u
#define SBIR_LVL_SUCC  1u
#define SBIR_LVL_MAX   2u
#define SBIR_LVL_IMAX  3u
#define SBIR_LVL_PARAM 4u

/* Node tags */
#define SBIR_NODE_SORT          0u
#define SBIR_NODE_BVAR          1u
#define SBIR_NODE_CONST         2u
#define SBIR_NODE_APP           3u
#define SBIR_NODE_LAM           4u
#define SBIR_NODE_PI            5u
#define SBIR_NODE_LET           6u
#define SBIR_NODE_PROJ          7u
#define SBIR_NODE_LIT_NAT       8u
#define SBIR_NODE_LIT_BITSTRING 9u
#define SBIR_NODE_LIT_DYADIC    10u

/* Dep kinds & flags */
#define SBIR_DEP_AXIOM     0u
#define SBIR_DEP_DEF       1u
#define SBIR_DEP_THM       2u
#define SBIR_DEP_INDUCTIVE 3u
#define SBIR_DEP_CTOR      4u
#define SBIR_DEP_REC       5u
#define SBIR_DEP_QUOT      6u
#define SBIR_DEP_OPAQUE    7u

#define SBIR_DEP_FLAG_IS_PROP_IND       (1u << 0)
#define SBIR_DEP_FLAG_IS_STD_AXIOM      (1u << 1)
#define SBIR_DEP_FLAG_IS_LOCAL_DECL     (1u << 2)
#define SBIR_DEP_FLAG_ALLOWS_LARGE_ELIM (1u << 3)
#define SBIR_DEP_FLAG_FORBIDDEN_AXIOM   (1u << 4)
/* Errata 1 (2026-11-27): designated builtin constant; aux0 = builtin id (spec §2a). */
#define SBIR_DEP_FLAG_BUILTIN           (1u << 5)
#define SBIR_DEP_FLAGS_VALID_MASK       0x3Fu
#define SBIR_BUILTIN_NAT                1u
#define SBIR_BUILTIN_BITSTRING          2u
#define SBIR_BUILTIN_DYADIC             3u
#define SBIR_BUILTIN_NAT_OP_BASE        16u

/* Engine ID */
#define SBIR_ENGINE_EXACT_VM_V1 1u

/* Step kinds */
#define SBIR_KIND_TYPING 1u
#define SBIR_KIND_WHNF   2u
#define SBIR_KIND_CONV   3u
#define SBIR_KIND_SUBST  4u
#define SBIR_KIND_EVAL   5u
#define SBIR_KIND_DECL   6u

/* Typing rules (kind = 1) */
#define SBIR_T_SORT          1u
#define SBIR_T_BVAR          2u
#define SBIR_T_CONST         3u
#define SBIR_T_APP           4u
#define SBIR_T_LAM           5u
#define SBIR_T_PI            6u
#define SBIR_T_LET           7u
#define SBIR_T_CONV          8u
#define SBIR_T_PROJ_TYPE     9u
#define SBIR_T_PROJ_PROOF    10u
#define SBIR_T_LIT_NAT       11u
#define SBIR_T_LIT_BITSTRING 12u
#define SBIR_T_LIT_DYADIC    13u

/* Reduction rules (kind = 2) */
#define SBIR_W_BETA       1u
#define SBIR_W_ZETA       2u
#define SBIR_W_DELTA      3u
#define SBIR_W_PROJ_RED   4u
#define SBIR_W_IOTA_PLAIN 5u
#define SBIR_W_IOTA_IDX   6u
#define SBIR_W_QUOT_RED   7u
#define SBIR_W_NAT_OP     8u

/* Nat op codes */
#define SBIR_NAT_OP_ADD  1u
#define SBIR_NAT_OP_SUB  2u
#define SBIR_NAT_OP_MUL  3u
#define SBIR_NAT_OP_DIV  4u
#define SBIR_NAT_OP_MOD  5u
#define SBIR_NAT_OP_GCD  6u
#define SBIR_NAT_OP_BEQ  7u
#define SBIR_NAT_OP_BLE  8u
#define SBIR_NAT_OP_POW  9u
#define SBIR_NAT_OP_LOG2 10u
#define SBIR_NAT_OP_LAND 11u
#define SBIR_NAT_OP_LOR  12u
#define SBIR_NAT_OP_XOR  13u
#define SBIR_NAT_OP_SHL  14u
#define SBIR_NAT_OP_SHR  15u

/* Conversion rules (kind = 3) */
#define SBIR_C_REFL        1u
#define SBIR_C_SYM         2u
#define SBIR_C_TRANS       3u
#define SBIR_C_SORT_EQ     4u
#define SBIR_C_WHNF        5u
#define SBIR_C_CONG_APP    6u
#define SBIR_C_CONG_LAM    7u
#define SBIR_C_CONG_PI     8u
#define SBIR_C_CONG_PROJ   9u
#define SBIR_C_PROOF_IRREL 10u
#define SBIR_C_EVAL        11u

/* Subst rules (kind = 4) */
#define SBIR_S_INST       1u
#define SBIR_S_LEVEL_INST 2u

/* Eval & Decl rules */
#define SBIR_E_EVAL 1u
#define SBIR_D_DECL 1u

/* VM Opcodes */
#define SBIR_VM_LOAD_NAT    1u
#define SBIR_VM_LOAD_NEG    2u
#define SBIR_VM_LOAD_BS     3u
#define SBIR_VM_LOAD_DYADIC 4u

#define SBIR_VM_INT_ADD 10u
#define SBIR_VM_INT_SUB 11u
#define SBIR_VM_INT_MUL 12u
#define SBIR_VM_INT_DIV 13u
#define SBIR_VM_INT_MOD 14u
#define SBIR_VM_INT_POW 15u
#define SBIR_VM_INT_GCD 16u
#define SBIR_VM_INT_EQ  17u
#define SBIR_VM_INT_LT  18u
#define SBIR_VM_INT_LE  19u

#define SBIR_VM_BV_AND   20u
#define SBIR_VM_BV_OR    21u
#define SBIR_VM_BV_XOR   22u
#define SBIR_VM_BV_NOT   23u
#define SBIR_VM_BV_SHL   24u
#define SBIR_VM_BV_SHR   25u
#define SBIR_VM_BV_ADD   26u
#define SBIR_VM_BV_MUL   27u
#define SBIR_VM_BV_CLMUL 28u
#define SBIR_VM_BV_EQ    29u

#define SBIR_VM_DY_ADD           30u
#define SBIR_VM_DY_SUB           31u
#define SBIR_VM_DY_MUL           32u
#define SBIR_VM_DY_SQR           33u
#define SBIR_VM_DY_NEG           34u
#define SBIR_VM_DY_LT            35u
#define SBIR_VM_DY_LE            36u
#define SBIR_VM_DY_STRICT_POS    37u
#define SBIR_VM_DY_CONTAINS_ZERO 38u

#define SBIR_VM_BOOL_NOT 40u
#define SBIR_VM_BOOL_AND 41u
#define SBIR_VM_BOOL_OR  42u

/* Verdicts */
typedef enum {
    SBIR_ACCEPT = 0,
    SBIR_REJECT = 1,
    SBIR_INCONCLUSIVE = 2
} sbir_verdict_t;

/* Detailed codes */
#define SBIR_CODE_OK               0u
#define SBIR_CODE_FORMAT           1u
#define SBIR_CODE_MERKLE           2u
#define SBIR_CODE_BAD_REF          3u
#define SBIR_CODE_STRATUM_ORDER    4u
#define SBIR_CODE_PREMISE_MISMATCH 5u
#define SBIR_CODE_UNKNOWN_RULE     6u
#define SBIR_CODE_VM_BAD_PROG      7u
#define SBIR_CODE_VM_TYPE_MISMATCH 8u
#define SBIR_CODE_VM_VAL_MISMATCH  9u
#define SBIR_CODE_FORBIDDEN_AXIOM  10u
#define SBIR_CODE_STEP_BUDGET      100u
#define SBIR_CODE_LIMB_OVERFLOW    101u
#define SBIR_CODE_LEVEL_BUDGET     102u
#define SBIR_CODE_DEPTH_LIMIT      103u
#define SBIR_CODE_VM_REG_LIMIT     104u
#define SBIR_CODE_BAD_BUILTIN      11u

typedef struct {
    uint32_t kind;
    uint32_t record_size;
    uint32_t record_count;
    uint32_t flags;
    uint64_t offset;
    uint64_t byte_len;
    uint8_t  sha256[32];
} sbir_section_t;

typedef struct {
    const uint8_t *bytes;
    size_t         len;
    uint32_t       version;
    uint32_t       flags;
    uint32_t       section_count;
    uint32_t       step_budget;
    uint32_t       max_limbs;
    uint32_t       level_budget;
    uint32_t       max_ctx_depth;
    uint8_t        core_merkle_root[32];
    uint8_t        decl_digest[32];
    sbir_section_t sections[SBIR_SECTION_COUNT];
} sbir_view_t;

typedef struct {
    sbir_verdict_t verdict;
    uint32_t       code;
    uint32_t       loc;
    uint32_t       steps_checked;
    uint8_t        merkle_root[32];
} sbir_result_t;

typedef struct {
    uint32_t len;
    uint32_t w[SBIR_MAX_LIMBS_CAP];
} sbir_bignat_t;

typedef struct {
    uint8_t       neg; /* 0 = non-negative, 1 = negative */
    sbir_bignat_t mag;
} sbir_bigint_t;

typedef struct {
    uint32_t bit_len;
    uint32_t words;
    uint32_t w[SBIR_MAX_LIMBS_CAP];
} sbir_bitstring_t;

typedef struct {
    sbir_bigint_t m;
    int32_t       m_exp;
    sbir_bignat_t err;
    int32_t       err_exp;
} sbir_dyadic_t;

#define SBIR_VM_MAX_REGS 64u

typedef enum {
    SBIR_TAG_INT = 0,
    SBIR_TAG_BITS = 1,
    SBIR_TAG_DY = 2,
    SBIR_TAG_BOOL = 3
} sbir_vm_tag_t;

typedef struct {
    sbir_vm_tag_t    tag;
    uint8_t          bval;
    sbir_bigint_t    ival;
    sbir_bitstring_t bsval;
    sbir_dyadic_t    dyval;
} sbir_vm_val_t;

/* Explicit workspace to avoid malloc/free and large stack frames */
typedef struct {
    sbir_vm_val_t regs[SBIR_VM_MAX_REGS];
    sbir_vm_val_t tmp_a;
    sbir_vm_val_t tmp_b;
    sbir_bignat_t nat_a;
    sbir_bignat_t nat_b;
    sbir_bignat_t nat_q;
    sbir_bignat_t nat_r;
} sbir_workspace_t;

/* Safe little-endian readers */
uint16_t sbir_rd_u16(const uint8_t *p, size_t off);
uint32_t sbir_rd_u32(const uint8_t *p, size_t off);
int32_t  sbir_rd_i32(const uint8_t *p, size_t off);
uint64_t sbir_rd_u64(const uint8_t *p, size_t off);

/* SHA-256 and 12-leaf Merkle tree */
void sbir_sha256(const uint8_t *data, size_t len, uint8_t out[32]);
void sbir_merkle_root_12(const uint8_t *leaves_flat, uint8_t out[32]);

/* BigNat operations (return 1 on success, 0 on limb overflow) */
void sbir_bignat_zero(sbir_bignat_t *a);
void sbir_bignat_norm(sbir_bignat_t *a);
int  sbir_bignat_cmp(const sbir_bignat_t *a, const sbir_bignat_t *b);
int  sbir_bignat_add(const sbir_bignat_t *a, const sbir_bignat_t *b, uint32_t max_l, sbir_bignat_t *out);
void sbir_bignat_sub_trunc(const sbir_bignat_t *a, const sbir_bignat_t *b, sbir_bignat_t *out);
int  sbir_bignat_mul(const sbir_bignat_t *a, const sbir_bignat_t *b, uint32_t max_l, sbir_bignat_t *out);
int  sbir_bignat_div_rem(const sbir_bignat_t *a, const sbir_bignat_t *b, uint32_t max_l, sbir_bignat_t *q, sbir_bignat_t *r);
int  sbir_bignat_shl(const sbir_bignat_t *a, uint32_t bits, uint32_t max_l, sbir_bignat_t *out);
void sbir_bignat_shr(const sbir_bignat_t *a, uint32_t bits, sbir_bignat_t *out);

/* Dyadic ball operations (return 1 on success, 0 on overflow) */
int sbir_dy_add(const sbir_dyadic_t *a, const sbir_dyadic_t *b, uint32_t max_l, sbir_dyadic_t *out);
int sbir_dy_sub(const sbir_dyadic_t *a, const sbir_dyadic_t *b, uint32_t max_l, sbir_dyadic_t *out);
int sbir_dy_mul(const sbir_dyadic_t *a, const sbir_dyadic_t *b, uint32_t max_l, sbir_dyadic_t *out);
int sbir_dy_lt(const sbir_dyadic_t *a, const sbir_dyadic_t *b, uint32_t max_l, int *out_res);
int sbir_dy_le(const sbir_dyadic_t *a, const sbir_dyadic_t *b, uint32_t max_l, int *out_res);
int sbir_dy_strict_pos(const sbir_dyadic_t *a, uint32_t max_l, int *out_res);
int sbir_dy_contains_zero(const sbir_dyadic_t *a, uint32_t max_l, int *out_res);

/* Universe level equivalence (returns SBIR_ACCEPT on ok, SBIR_INCONCLUSIVE on budget) */
sbir_verdict_t sbir_level_eq(const sbir_view_t *v, uint32_t a, uint32_t b, int *out_eq);
sbir_verdict_t sbir_level_is_zero(const sbir_view_t *v, uint32_t a, int *out_zero);
sbir_verdict_t sbir_level_eq_imax(const sbir_view_t *v, uint32_t w, uint32_t u, uint32_t v_lv, int *out_eq);

/* Header & view parser + full buffer checker */
sbir_verdict_t sbir_parse_view(const uint8_t *buf, size_t len, sbir_view_t *out, uint32_t *out_code, uint32_t *out_loc);
void           sbir_check_buffer(const uint8_t *buf, size_t len, sbir_workspace_t *ws, sbir_result_t *out);

#endif /* SBIR_MICRO_H */
