# Silicon Binary IR (`SBIR v2`) Formal Specification

Status: **v2.0-draft (Mathlib-complete kernel extension over `SBIR v1`)**
Supersedes/Extends: [`SBIR_v1.md`](SBIR_v1.md), [`RULE_TABLE_v1.md`](RULE_TABLE_v1.md)

## 1. Overview & Motivation

`SBIR v1` established a zero-copy, allocation-free, Merkle-authenticated binary proof-trace format for core CIC typing, non-indexed/indexed inductives, quotients, and exact integer/dyadic VM evaluation. A 5x adversarial audit against Mathlib and Lean 4.37 kernel semantics identified eight structural gaps required to check arbitrary Mathlib declarations without trust-base loopholes:

1. **`C_ETA_FUN`**: Function eta-equivalence.
2. **`C_ETA_STRUCT`**: 1-constructor non-`Prop` structure eta-equivalence.
3. **`BUILTIN_NAT` Inductive Bridge**: `Nat.zero`/`Nat.succ` constructor & recursor bridge, plus `Bool`-valued `BEQ`/`BLE`.
4. **`W_DELTA_LOCAL`**: Local `let`-binding unfolding in `Γ`.
5. **`C_CONST_EQ`**: Universe-level congruence (`level_eq`) on `Const` universe arguments.
6. **`Prop`-struct `W_PROJ_RED` / `C_CONG_PROJ`**: Projection reduction and congruence for `Prop` structures under `T_PROJ_PROOF` discipline.
7. **Mutual & Nested Inductives**: Joint strict positivity and multi-motive recursors (`num_motives >= 1`).
8. **Non-tautological `E_EVAL` Term-to-Value Binding**: Deterministic term-to-bytecode compilation binding `lhs` to the VM program producing `rhs`.

---

## 2. Wire Format Header & Versioning (`SBIR v2`)

All `SBIR v1` section layouts (`LEVELS`, `LISTS`, `LIMBS`, `BITSTRINGS`, `DYADICS`, `NODES`, `DEPS`, `ENGINE_TABLE`, `VM_CODE`, `CONTEXTS`, `STEPS`) and the 12-leaf SHA-256 Merkle root construction remain binary-compatible, with the following version/flag extensions:

| Offset | Size | Field | `SBIR v2` Rule |
|---|---|---|---|
| `0` | 8 | `magic` | `b"SBIR\0\0v2"` (or `b"SBIR\0\0v1"` when `version == 1`) |
| `8` | 4 | `version` | `2` (strictly required for `v2` rules below) |
| `12` | 4 | `flags` | Bit 0: `HAS_E_EVAL`; Bit 1: `HAS_INDUCTIVE_DECL`; Bit 2: `HAS_MUTUAL_NESTED`; Bit 3: `HAS_V2_BUILTINS`; bits `4..31` must be `0` |

All budget caps (`step_budget`, `max_limbs`, `level_budget`, `max_ctx_depth`), 16-byte section alignment, zero padding, and strict backward DAG acyclicity (`child < index`) are unchanged from `SBIR v1`.

---

## 3. New & Extended Kernel Rules

### 3.1 Function & Structure Eta-Equivalence (`C_ETA_FUN`, `C_ETA_STRUCT`)

| Rule | ID (`kind = 3`) | Operands | Soundness Condition |
|---|---|---|---|
| `C_ETA_FUN` | `12` | `r0 = lhs`, `r1 = rhs`, `r2 = t_lhs`, `r3 = t_rhs` | One side is `Lam(dom, App(shift(1, f), BVar(0)))` and the other is `f` (up to symmetry); `t_lhs` proves `Γ ⊢ lhs : Pi(dom, cod)` and `t_rhs` proves `Γ ⊢ rhs : Pi(dom, cod)`. |
| `C_ETA_STRUCT` | `13` | `r0 = lhs`, `r1 = rhs`, `r2 = t_lhs`, `r3 = t_rhs`, `r4 = ind_dep` | `ind_dep` is a verified 1-constructor non-`Prop` structure (`is_prop_ind == 0`, `num_ctors == 1`, `num_fields == nf`). One side is `s` and the other is `App(..App(Const(ctor, us), params[0..np-1].., Proj(ind_dep, 0, s), ..., Proj(ind_dep, nf-1, s)))`. Both `t_lhs` and `t_rhs` prove typing at the same `Ind` application `App(..App(Const(ind_dep, us), params..), indices..)`. |

### 3.2 `BUILTIN_NAT` Inductive Bridge & `Bool`-Valued `BEQ`/`BLE`

In `SBIR v1` (Errata 1), `BUILTIN_NAT` was an opaque axiom with `Nat`-valued `BEQ`/`BLE` (`0`/`1`), which mismatched Lean 4's inductive `Nat` (`Nat.zero`, `Nat.succ`) and `Bool`-valued `Nat.beq`/`Nat.ble`. `SBIR v2` adds:

1. **Builtin Designations (`DEP_FLAG_BUILTIN`)**:
   - `aux0 = 4`: `BUILTIN_BOOL` (`Type`), `aux0 = 5`: `BUILTIN_BOOL_FALSE` (`Const(bool, [])`), `aux0 = 6`: `BUILTIN_BOOL_TRUE` (`Const(bool, [])`).
   - `aux0 = 7`: `BUILTIN_NAT_ZERO` (`Const(nat, [])`), `aux0 = 8`: `BUILTIN_NAT_SUCC` (`Pi(N, N)`).
   - `aux0 = 23` (`16 + 7`, `W_NAT_OP` `BEQ`) and `aux0 = 24` (`16 + 8`, `W_NAT_OP` `BLE`): in `SBIR v2`, `ty_node` is `Pi(N, Pi(N, Const(bool, [])))` and `W_NAT_OP` reduces to `Const(bool_true, [])` or `Const(bool_false, [])` (while `v1` `0`/`1` `LitNat` remains gated to `version == 1`).
2. **Bridge Reduction Rules (`kind = 2`)**:
   - `W_NAT_ZERO` (`9`): `Const(nat_zero, []) ~> LitNat(0)`.
   - `W_NAT_SUCC` (`10`): `App(Const(nat_succ, []), LitNat(n)) ~> LitNat(n + 1)`.
   - `W_IOTA_NAT` (`11`): `Nat.rec` (or `ind_nat` recursor) applied to `LitNat(0)` reduces to the `zero` minor; applied to `LitNat(n + 1)` reduces to `App(App(succ_minor, LitNat(n)), App(..rec.., LitNat(n)))`, guarded by `step_budget` and `max_limbs`.

### 3.3 Local `let`-Binding Unfolding (`W_DELTA_LOCAL`)

| Rule | ID (`kind = 2`) | Operands | Soundness Condition |
|---|---|---|---|
| `W_DELTA_LOCAL` | `12` | `r0 = BVar(k)`, `r1 = rhs` | `k < depth(Γ)`, context entry `k` in `CONTEXTS` has `val_node != SBIR_NONE_U32`, and `rhs` equals `shift(k + 1, entry_k.val_node)` (verified structurally via `S_SHIFT` or direct shifted-node equality). |

### 3.4 Universe-Level Congruence on `Const` (`C_CONST_EQ`)

| Rule | ID (`kind = 3`) | Operands | Soundness Condition |
|---|---|---|---|
| `C_CONST_EQ` | `14` | `r0 = Const(d, us)`, `r1 = Const(d, vs)` | Both sides have the same declaration `d` (`d < dep_count`) with `|us| == |vs| == deps[d].num_uparams`, and for every `0 <= j < |us|`, `level_eq(us[j], vs[j]) == true`. |

### 3.5 `Prop`-Structure Projection Reduction & Congruence (`W_PROJ_RED`, `C_CONG_PROJ`)

In `SBIR v1`, `W_PROJ_RED` and `C_CONG_PROJ` rejected all `is_prop_ind == 1` structures. In `SBIR v2`, `Prop`-structure projections are permitted **iff** the `T_PROJ_PROOF` soundness guard holds:
- **`W_PROJ_RED` (`Prop` extension)**: When `is_prop_ind == 1`, `lhs = Proj(ind, field, ctor_app)` reduces to `ctor_app` argument `np + field` **only if** `r2` is a `T_PROJ_PROOF` (or `field_ty : Sort(0)`) step proving the projected field is a `Prop` and all earlier referenced fields are `Prop` (no data extraction from `Prop`).
- **`C_CONG_PROJ` (`Prop` extension)**: When `is_prop_ind == 1`, `Proj(ind, field, s1) ≡ Proj(ind, field, s2)` holds from `r2: s1 ≡ s2` **provided** `r3` proves `Γ ⊢ field_ty : Sort(0)` (and `dep_proof_list` holds for earlier fields), ensuring proof irrelevance and zero `Prop`-to-`Type` leakage.

### 3.6 Mutual & Nested Inductives

`DEPS` records for mutual/nested inductives carry `DEP_FLAG_MUTUAL` (`1 << 6`) or `DEP_FLAG_NESTED` (`1 << 7`) with `spec_off / spec_len` pointing to the `LISTS` slice of group members:

1. **Mutual Inductives**:
   - Every `DEP_INDUCTIVE` in a mutual group `M = [I_0, ..., I_{m-1}]` shares the same `aux1 = group_id` and `aux2 = total_ctors`.
   - **Joint Strict Positivity**: Every constructor argument type `A` of every `I_k ∈ M` is checked so that no `I_j ∈ M` appears strictly negatively (to the left of an odd number of `Pi`s) anywhere in `A`, generalizing the `SBIR v1` negative-cycle guard across the entire mutual block.
   - **Multi-Motive Recursors**: `DEP_REC` has `num_motives == m` (`aux1`), one motive per `I_j ∈ M`, and `num_minors == sum_j num_ctors(I_j)`. `W_IOTA_PLAIN` / `W_IOTA_IDX` dispatches on the major premise's constructor `c` to the corresponding minor premise and recursively applies the appropriate mutual recursor `rec_j`.
2. **Nested Inductives**:
   - When an inductive `I` appears inside a strictly positive parameter position of an already-verified inductive container `C` (e.g., `List I`, `Option I`, `Prod A I`) in a constructor argument of `I`, `sbir-inductive` verifies:
     - `C` is already declared (`C < I` in `DEPS`);
     - `I` only occurs in `C`'s strictly positive parameter slots (never in index or negative positions);
     - The auxiliary/nested recursor minors in `DEP_REC` match the container's `map`/`rec` telescope.

### 3.7 Non-Tautological `E_EVAL` Term-to-Value Binding

In `SBIR v1` Errata 2, `E_EVAL` required `lhs == rhs` structurally, making `E_EVAL` tautological inside SBIR. In `SBIR v2`:
- `E_EVAL` binds `r0 = lhs_term` to `r1 = rhs_lit` via a **kernel-verified deterministic compiler** `compile_sbir_expr`:
  - `lhs_term` must be a closed expression built from `LitNat`, `LitBitString`, `LitDyadic`, and designated `BUILTIN_*` operations (`BUILTIN_NAT_OP`, `BUILTIN_DYADIC_OP`, `BUILTIN_BV_OP`).
  - The checker compiles `lhs_term` deterministically to a slice of `VM_CODE` instructions `expected_prog` and verifies `VM_CODE[pc_start .. pc_start + pc_len) == expected_prog` instruction-for-instruction!
  - `SBIR_EXACT_VM_V2` executes `expected_prog` within `step_limit <= header.step_budget` and verifies the final register equals `rhs_lit`.
  - In `EvalVM/Soundness.lean`, `compile_evalVM_sound` proves in Lean 4's kernel that for any `DyExpr`, `evalVM env (e.compile 0).1 fuel = some (.dyadic b)` implies `e.evalBall env = some b` and `b.Contains q`.

---

## 4. Mechanized Verification Targets (`SBIR v2`)

| Layer | Artifact | Verified Properties |
|---|---|---|
| Lean 4.37 | `lean/SiliconIR/Verify/SbirSoundness.lean` | `T_CONV`, `W_BETA`, `C_REFL`/`C_SYM`/`C_TRANS` with non-trivial `Prop` model (`Type : Type` rejected), `checkTrace_sound`, `consistency`, `sbirCtxOk_nonempty` |
| Lean 4.37 | `lean/SiliconIR/EvalVM/Soundness.lean` | `DyExpr.compile` -> `evalVM` -> `DyExpr.evalBall` -> `DyadicBall.Contains` soundness |
| Coq 8.18 | `formal/rocq/SBIR_v1.v` | `level_eqb`-aware `term_eqb`, `StepConv` + `StepBeta` + `StepApp`/`StepLam`/`StepPi`, `checkTrace_sound`, `consistency`, `sbirCtxOk_nonempty`, `coqchk -silent` |
| CBMC 6.11 | `checker/sbir-c99/cbmc_harness.c` | Bounded symbolic `sbir_check_buffer` + `uint64_t` bitstring `blen >= 0xFFFFFFE0` overflow guard |
| Kani 0.68 | `checker/sbir-format/src/kani_proofs.rs` | `SbirView::verify_merkle` panic-freedom + `decl_digest` tamper rejection + bounded `validate_internals` |
