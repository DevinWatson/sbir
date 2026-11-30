//! Wire format constants, enums, and fixed-width record types for SBIR v1.

pub const MAGIC: [u8; 8] = *b"SBIR\0\0v1";
pub const VERSION: u32 = 1;
pub const MAGIC_V2: [u8; 8] = *b"SBIR\0\0v2";
pub const VERSION_V2: u32 = 2;
pub const SECTION_COUNT: usize = 11;
pub const HEADER_SIZE: usize = 128;
pub const SECTION_ENTRY_SIZE: usize = 64;
pub const DIR_END: usize = HEADER_SIZE + SECTION_COUNT * SECTION_ENTRY_SIZE; // 832
pub const NONE: u32 = u32::MAX;

pub const MAX_STEP_BUDGET: u32 = 16_777_216;
pub const MAX_LIMBS_CAP: u32 = 4096;
pub const MAX_LEVEL_BUDGET: u32 = 65_536;
pub const MAX_CTX_DEPTH_CAP: u32 = 4096;

pub const HEADER_FLAG_HAS_E_EVAL: u32 = 1 << 0;
pub const HEADER_FLAG_HAS_INDUCTIVE: u32 = 1 << 1;
pub const HEADER_FLAG_HAS_MUTUAL_NESTED: u32 = 1 << 2;
pub const HEADER_FLAG_HAS_V2_BUILTINS: u32 = 1 << 3;
pub const HEADER_FLAGS_VALID_MASK: u32 = HEADER_FLAG_HAS_E_EVAL | HEADER_FLAG_HAS_INDUCTIVE;
pub const HEADER_FLAGS_V2_VALID_MASK: u32 =
    HEADER_FLAGS_VALID_MASK | HEADER_FLAG_HAS_MUTUAL_NESTED | HEADER_FLAG_HAS_V2_BUILTINS;

pub const SEC_LEVELS: u32 = 0;
pub const SEC_LISTS: u32 = 1;
pub const SEC_LIMBS: u32 = 2;
pub const SEC_BITSTRINGS: u32 = 3;
pub const SEC_DYADICS: u32 = 4;
pub const SEC_NODES: u32 = 5;
pub const SEC_DEPS: u32 = 6;
pub const SEC_ENGINE_TABLE: u32 = 7;
pub const SEC_VM_CODE: u32 = 8;
pub const SEC_CONTEXTS: u32 = 9;
pub const SEC_STEPS: u32 = 10;

pub const SECTION_RECORD_SIZES: [u32; SECTION_COUNT] = [
    16, // LEVELS
    4,  // LISTS
    4,  // LIMBS
    16, // BITSTRINGS
    32, // DYADICS
    32, // NODES
    64, // DEPS
    16, // ENGINE_TABLE
    16, // VM_CODE
    16, // CONTEXTS
    48, // STEPS
];

// Level tags
pub const LVL_ZERO: u8 = 0;
pub const LVL_SUCC: u8 = 1;
pub const LVL_MAX: u8 = 2;
pub const LVL_IMAX: u8 = 3;
pub const LVL_PARAM: u8 = 4;

// Node tags
pub const NODE_SORT: u8 = 0;
pub const NODE_BVAR: u8 = 1;
pub const NODE_CONST: u8 = 2;
pub const NODE_APP: u8 = 3;
pub const NODE_LAM: u8 = 4;
pub const NODE_PI: u8 = 5;
pub const NODE_LET: u8 = 6;
pub const NODE_PROJ: u8 = 7;
pub const NODE_LIT_NAT: u8 = 8;
pub const NODE_LIT_BITSTRING: u8 = 9;
pub const NODE_LIT_DYADIC: u8 = 10;

// Dep kinds
pub const DEP_AXIOM: u8 = 0;
pub const DEP_DEF: u8 = 1;
pub const DEP_THM: u8 = 2;
pub const DEP_INDUCTIVE: u8 = 3;
pub const DEP_CTOR: u8 = 4;
pub const DEP_REC: u8 = 5;
pub const DEP_QUOT: u8 = 6;
pub const DEP_OPAQUE: u8 = 7;

// Dep flags
pub const DEP_FLAG_IS_PROP_IND: u8 = 1 << 0;
pub const DEP_FLAG_IS_STD_AXIOM: u8 = 1 << 1;
pub const DEP_FLAG_IS_LOCAL_DECL: u8 = 1 << 2;
pub const DEP_FLAG_ALLOWS_LARGE_ELIM: u8 = 1 << 3;
pub const DEP_FLAG_FORBIDDEN_AXIOM: u8 = 1 << 4; // marks ofReduceBool/sorry/unsafe if ever tagged
/// Errata 1 (2026-11-27): the dependency is a designated builtin constant;
/// `aux0` holds its `BUILTIN_*` id (spec/RULE_TABLE_v1.md §2a).
pub const DEP_FLAG_BUILTIN: u8 = 1 << 5;
pub const DEP_FLAGS_VALID_MASK: u8 = 0x3F;

// Builtin ids (`DEPS.aux0` of a `DEP_FLAG_BUILTIN` axiom), spec §2a.
pub const BUILTIN_NAT: u32 = 1;
pub const BUILTIN_BITSTRING: u32 = 2;
pub const BUILTIN_DYADIC: u32 = 3;
// SBIR v2 builtins:
pub const BUILTIN_BOOL: u32 = 4;
pub const BUILTIN_BOOL_FALSE: u32 = 5;
pub const BUILTIN_BOOL_TRUE: u32 = 6;
pub const BUILTIN_NAT_ZERO: u32 = 7;
pub const BUILTIN_NAT_SUCC: u32 = 8;
/// `BUILTIN_NAT_OP_BASE + op` designates the `Nat` function of `W_NAT_OP` operation `op`.
pub const BUILTIN_NAT_OP_BASE: u32 = 16;

// Engine IDs
pub const ENGINE_EXACT_VM_V1: u32 = 1;

// Step kinds
pub const KIND_TYPING: u8 = 1;
pub const KIND_WHNF: u8 = 2;
pub const KIND_CONV: u8 = 3;
pub const KIND_SUBST: u8 = 4;
pub const KIND_EVAL: u8 = 5;
pub const KIND_DECL: u8 = 6;

// Typing rules (kind 1)
pub const T_SORT: u8 = 1;
pub const T_BVAR: u8 = 2;
pub const T_CONST: u8 = 3;
pub const T_APP: u8 = 4;
pub const T_LAM: u8 = 5;
pub const T_PI: u8 = 6;
pub const T_LET: u8 = 7;
pub const T_CONV: u8 = 8;
pub const T_PROJ_TYPE: u8 = 9;
pub const T_PROJ_PROOF: u8 = 10;
pub const T_LIT_NAT: u8 = 11;
pub const T_LIT_BITSTRING: u8 = 12;
pub const T_LIT_DYADIC: u8 = 13;

// Reduction rules (kind 2)
pub const W_BETA: u8 = 1;
pub const W_ZETA: u8 = 2;
pub const W_DELTA: u8 = 3;
pub const W_PROJ_RED: u8 = 4;
pub const W_IOTA_PLAIN: u8 = 5;
pub const W_IOTA_IDX: u8 = 6;
pub const W_QUOT_RED: u8 = 7;
pub const W_NAT_OP: u8 = 8;
// SBIR v2 reduction rules:
pub const W_NAT_ZERO: u8 = 9;
pub const W_NAT_SUCC: u8 = 10;
pub const W_IOTA_NAT: u8 = 11;
pub const W_DELTA_LOCAL: u8 = 12;

// Nat op codes (for W_NAT_OP)
pub const NAT_OP_ADD: u32 = 1;
pub const NAT_OP_SUB: u32 = 2;
pub const NAT_OP_MUL: u32 = 3;
pub const NAT_OP_DIV: u32 = 4;
pub const NAT_OP_MOD: u32 = 5;
pub const NAT_OP_GCD: u32 = 6;
pub const NAT_OP_BEQ: u32 = 7;
pub const NAT_OP_BLE: u32 = 8;
pub const NAT_OP_POW: u32 = 9;
pub const NAT_OP_LOG2: u32 = 10;
pub const NAT_OP_LAND: u32 = 11;
pub const NAT_OP_LOR: u32 = 12;
pub const NAT_OP_XOR: u32 = 13;
pub const NAT_OP_SHL: u32 = 14;
pub const NAT_OP_SHR: u32 = 15;

// Conversion rules (kind 3)
pub const C_REFL: u8 = 1;
pub const C_SYM: u8 = 2;
pub const C_TRANS: u8 = 3;
pub const C_SORT_EQ: u8 = 4;
pub const C_WHNF: u8 = 5;
pub const C_CONG_APP: u8 = 6;
pub const C_CONG_LAM: u8 = 7;
pub const C_CONG_PI: u8 = 8;
pub const C_CONG_PROJ: u8 = 9;
pub const C_PROOF_IRREL: u8 = 10;
pub const C_EVAL: u8 = 11;
// SBIR v2 conversion rules:
pub const C_ETA_FUN: u8 = 12;
pub const C_ETA_STRUCT: u8 = 13;
pub const C_CONST_EQ: u8 = 14;

// Subst rules (kind 4)
pub const S_INST: u8 = 1;
pub const S_LEVEL_INST: u8 = 2;

// Eval rules (kind 5)
pub const E_EVAL: u8 = 1;

// Decl rules (kind 6)
pub const D_DECL: u8 = 1;

// VM Opcodes (SBIR_EXACT_VM_V1)
pub const VM_LOAD_NAT: u16 = 1;
pub const VM_LOAD_NEG_INT: u16 = 2;
pub const VM_LOAD_BS: u16 = 3;
pub const VM_LOAD_DYADIC: u16 = 4;

pub const VM_INT_ADD: u16 = 10;
pub const VM_INT_SUB: u16 = 11;
pub const VM_INT_MUL: u16 = 12;
pub const VM_INT_DIV: u16 = 13;
pub const VM_INT_MOD: u16 = 14;
pub const VM_INT_POW: u16 = 15;
pub const VM_INT_GCD: u16 = 16;
pub const VM_INT_EQ: u16 = 17;
pub const VM_INT_LT: u16 = 18;
pub const VM_INT_LE: u16 = 19;

pub const VM_BV_AND: u16 = 20;
pub const VM_BV_OR: u16 = 21;
pub const VM_BV_XOR: u16 = 22;
pub const VM_BV_NOT: u16 = 23;
pub const VM_BV_SHL: u16 = 24;
pub const VM_BV_SHR: u16 = 25;
pub const VM_BV_ADD: u16 = 26;
pub const VM_BV_MUL: u16 = 27;
pub const VM_BV_CLMUL: u16 = 28;
pub const VM_BV_EQ: u16 = 29;

pub const VM_DY_ADD: u16 = 30;
pub const VM_DY_SUB: u16 = 31;
pub const VM_DY_MUL: u16 = 32;
pub const VM_DY_SQR: u16 = 33;
pub const VM_DY_NEG: u16 = 34;
pub const VM_DY_LT: u16 = 35;
pub const VM_DY_LE: u16 = 36;
pub const VM_DY_STRICT_POS: u16 = 37;
pub const VM_DY_CONTAINS_ZERO: u16 = 38;

pub const VM_BOOL_NOT: u16 = 40;
pub const VM_BOOL_AND: u16 = 41;
pub const VM_BOOL_OR: u16 = 42;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub version: u32,
    pub flags: u32,
    pub section_count: u32,
    pub step_budget: u32,
    pub max_limbs: u32,
    pub level_budget: u32,
    pub max_ctx_depth: u32,
    pub core_merkle_root: [u8; 32],
    pub decl_digest: [u8; 32],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SectionEntry {
    pub kind: u32,
    pub record_size: u32,
    pub record_count: u32,
    pub flags: u32,
    pub offset: u64,
    pub byte_len: u64,
    pub sha256: [u8; 32],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LevelRec {
    pub tag: u8,
    pub a: u32,
    pub b: u32,
    pub depth: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BitStringRec {
    pub bit_len: u32,
    pub word_off: u32,
    pub flags: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DyadicRec {
    pub m_sign: u8,
    pub m_limb_off: u32,
    pub m_limb_len: u32,
    pub m_exp: i32,
    pub err_limb_off: u32,
    pub err_limb_len: u32,
    pub err_exp: i32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NodeRec {
    pub tag: u8,
    pub flags: u8,
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub lbv: u32,
    pub hash_lo: u32,
    pub hash_hi: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DepRec {
    pub kind: u8,
    pub flags: u8,
    pub num_uparams: u16,
    pub ty_node: u32,
    pub val_node: u32,
    pub spec_off: u32,
    pub spec_len: u32,
    pub aux0: u32,
    pub aux1: u32,
    pub aux2: u32,
    pub stmt_digest: [u8; 32],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EngineRec {
    pub engine_id: u32,
    pub exact_integer: u32,
    pub max_opcodes: u32,
    pub flags: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VmInstr {
    pub opcode: u16,
    pub flags: u16,
    pub dst: u32,
    pub src0: u32,
    pub src1: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CtxRec {
    pub parent: u32,
    pub ty_node: u32,
    pub val_node: u32,
    pub depth: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepRec {
    pub kind: u8,
    pub rule: u8,
    pub flags: u16,
    pub level: u32,
    pub ctx_id: u32,
    pub r: [u32; 8],
}

#[inline]
pub fn read_u16_le(b: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([b[off], b[off + 1]])
}

#[inline]
pub fn read_u32_le(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

#[inline]
pub fn read_i32_le(b: &[u8], off: usize) -> i32 {
    i32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

#[inline]
pub fn read_u64_le(b: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        b[off], b[off + 1], b[off + 2], b[off + 3], b[off + 4], b[off + 5], b[off + 6], b[off + 7],
    ])
}

#[inline]
pub fn align16(v: usize) -> usize {
    (v + 15) & !15
}
