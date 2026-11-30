# Silicon Binary IR (`SBIR v1`) Wire Format Specification

Status: **v1.0-draft (Phase 1 baseline)**

## 1. Design Goals

1. **Zero-copy, alignment-safe binary layout:** Every section starts on a 16-byte boundary and consists of fixed-width little-endian records suitable for `mmap` on CPU and bulk DMA upload on GPU.
2. **Hard separation of truth and presentation:** Core `.sbir` files contain zero strings, zero binder names, zero macro scopes, zero floating-point values, and zero global `EnvExtension` state. All human-facing metadata lives in an optional, untrusted `.sbview` sidecar outside the Core Merkle root.
3. **Linear DAG validation:** All arena references (`LEVELS`, `NODES`, `CONTEXTS`, `VM_CODE`, `STEPS`) must point strictly backward (`child < index`), making cycles structurally impossible in one linear pass.
4. **Explicit resource budgets:** Every bounded operation (`step_budget`, `max_limbs`, `level_budget`, `max_ctx_depth`) is committed inside the Merkle-hashed header. Exceeding any budget yields `INCONCLUSIVE`, never `ACCEPT`.

## 2. File Header (128 bytes, offset `0..128`)

All integers are little-endian. Unused reserved bytes MUST be zero.

| Offset | Size | Field | Rule |
|---|---|---|---|
| `0` | 8 | `magic` | Must equal `b"SBIR\0\0v1"` |
| `8` | 4 | `version` | Must equal `1` |
| `12` | 4 | `flags` | Bit 0: `HAS_E_EVAL`; Bit 1: `HAS_INDUCTIVE_DECL`; bits 2..31 must be 0 |
| `16` | 4 | `section_count` | Must equal `11` |
| `20` | 4 | `step_budget` | `1 <= step_budget <= 16_777_216` |
| `24` | 4 | `max_limbs` | `1 <= max_limbs <= 4096` (up to 131,072 bits) |
| `28` | 4 | `level_budget` | `1 <= level_budget <= 65_536` |
| `32` | 4 | `max_ctx_depth` | `1 <= max_ctx_depth <= 4096` |
| `36` | 4 | `reserved0` | Must be `0` |
| `40` | 32 | `core_merkle_root` | Domain-separated SHA-256 Merkle root (Section 4) |
| `72` | 32 | `decl_digest` | Content digest of primary declaration (or `[0; 32]`) |
| `104` | 24 | `reserved1` | Must be `[0; 24]` |

## 3. Section Directory (`11 * 64 = 704` bytes, offset `128..832`)

Sections appear in strict ascending order `kind = 0..=10`. Each entry is 64 bytes:

| Offset | Size | Field | Rule |
|---|---|---|---|
| `0` | 4 | `kind` | Must equal entry index `0..=10` |
| `4` | 4 | `record_size` | Must match the canonical fixed record size for `kind` |
| `8` | 4 | `record_count` | Number of records in section |
| `12` | 4 | `flags` | Must be `0` |
| `16` | 8 | `offset` | 16-byte aligned, `>= 832`, monotonically non-overlapping |
| `24` | 8 | `byte_len` | Must equal `record_count * record_size` |
| `32` | 32 | `sha256` | Exact SHA-256 of `file[offset .. offset + byte_len]` |

Any inter-section 16-byte alignment padding bytes MUST be zero. No trailing bytes are permitted after the final padded section.

### Canonical Section Table

| Kind | Name | Record Size | Contents |
|---|---|---|---|
| `0` | `LEVELS` | 16 B | Universe level DAG (`Zero`, `Succ`, `Max`, `IMax`, `Param`) |
| `1` | `LISTS` | 4 B | Flat `u32` index pool for variable-length index runs |
| `2` | `LIMBS` | 4 B | Flat canonical little-endian `u32` limb pool (no trailing zeros) |
| `3` | `BITSTRINGS` | 16 B | Canonical fixed-width bit strings referencing `LIMBS` |
| `4` | `DYADICS` | 32 B | Exact dyadic balls `(m_sign, m_limbs, m_exp, err_limbs, err_exp)` |
| `5` | `NODES` | 32 B | Expression DAG (de Bruijn + content-addressed `DEPS`, zero strings) |
| `6` | `DEPS` | 64 B | Content-addressed declaration & dependency records |
| `7` | `ENGINE_TABLE` | 16 B | Exact-evaluation engine table (`exact_integer == 1` mandatory) |
| `8` | `VM_CODE` | 16 B | Acyclic SSA bytecode for deterministic `E_EVAL` |
| `9` | `CONTEXTS` | 16 B | Immutable local context DAG |
| `10` | `STEPS` | 48 B | Flat dependency-leveled proof certificate rows |

## 4. Merkle Root Construction

To bind budgets and every section tamper-evidently:

- **Leaf 0 (Budgets):** `SHA256(0x00 || version_le || flags_le || step_budget_le || max_limbs_le || level_budget_le || max_ctx_depth_le)`
- **Leaves `1..=11` (Sections `k = 0..=10`):** `SHA256(0x00 || kind_le || record_size_le || record_count_le || byte_len_le || section_sha256)`
- **Internal nodes:** Binary Merkle tree over the 12 leaves (padding odd levels by duplicating the final node): `SHA256(0x01 || left || right)`.

## 5. Exact Binary Primitive Encodings

### 5.1 Canonical Limbs (`LIMBS`)
A non-negative integer is a slice `(off, len)` in `LIMBS` representing $\sum_{i=0}^{\text{len}-1} L_i \cdot 2^{32i}$.
- `len == 0` encodes `0`.
- If `len > 0`, the highest limb `L[len - 1]` MUST be non-zero (canonicality).
- `len <= header.max_limbs`.

### 5.2 Bit Strings (`BITSTRINGS`, 16 B)
`bit_len: u32, word_off: u32, flags: u32, reserved: u32`
- Stored as `ceil(bit_len / 32)` little-endian `u32` words in `LIMBS` starting at `word_off`.
- Unused high bits above `bit_len % 32` in the final word MUST be zero.

### 5.3 Dyadic Balls (`DYADICS`, 32 B)
Represents the closed exact real interval $[m \cdot 2^e - r_m \cdot 2^{r_e},\; m \cdot 2^e + r_m \cdot 2^{r_e}]$:
- `m_sign: u8` (`0` for non-negative, `1` for negative; MUST be `0` when `m_limb_len == 0`).
- `flags: u8 = 0`, `pad: u16 = 0`.
- `m_limb_off: u32`, `m_limb_len: u32`, `m_exp: i32`.
- `err_limb_off: u32`, `err_limb_len: u32`, `err_exp: i32`.
- `reserved: u32 = 0`.
- Both `m` and `err` slices must be canonical limbs. No floating-point representation exists anywhere in `.sbir`.

## 6. Presentation Sidecar (`.sbview` — Untrusted)

`.sbview` is a separate optional file (JSON or binary) mapping `dep_id -> Lean name`, `step_id -> {file, line, col, tactic}`, and `node_id -> binder names`. The checker NEVER reads `.sbview`; `.sbview` is used strictly by Layer 4 diagnostics and reverse projection.
