# `SBIR v1` Declarative Rule Table & Exact VM Specification

Status: **v1.0-draft (Phase 1 baseline)**

## 1. Verdict Taxonomy & Exit Codes

Every check returns a deterministic `Verdict`:

| Verdict | Lean Kernel Arena Exit Code | Meaning |
|---|---|---|
| `Accept` | `0` | All sections, Merkle root, inductive checks, and proof steps verified cleanly. |
| `Reject(reason, location)` | `1` | Structural, cryptographic, typing, reduction, conversion, inductive, or evaluation violation. |
| `Inconclusive(reason, location)` | `2` | Deterministic budget exhaustion (`STEP_BUDGET`, `LIMB_OVERFLOW`, `LEVEL_BUDGET`, `DEVICE_LIMIT`) or declined unsupported feature. Never treated as `Accept`. |

## 2. Structural & Global Pre-Checks

Before checking `STEPS`, `sbir-core` and `sbir-inductive` verify:
1. Header magic, version, reserved zeros, budget caps, 16-byte section alignment, zero padding, section SHA-256 digests, and `core_merkle_root`.
2. Strict DAG acyclicity (`child < idx`) for `LEVELS`, `NODES`, `CONTEXTS`, `VM_CODE`, and `STEPS`.
3. Canonicality of all `LIMBS` slices (no trailing zero limbs in `NODE_LIT_NAT`, `DYADICS`, `VM_LOAD_NAT`, `VM_LOAD_NEG_INT`), `BITSTRINGS` (masked high bits), and `DYADICS` (no `-0`, checked exponent arithmetic). `BigNat::verify_divmod(a, b, q, r)` verifies `b != 0 && r < b && a == b*q + r` with canonical inputs and zero overflow.
4. Verified loose bound variable bound (`lbv`) recomputed for every node in `NODES`.
5. Every `ENGINE_TABLE` entry has `engine_id != 0` and `exact_integer == 1`.
6. Every `DEPS` record has a valid `stmt_digest` matching its structural `(kind, num_uparams, ty_node, val_node, spec_words)`, and bans `Lean.ofReduceBool` / non-standard axioms (`DEP_FLAG_FORBIDDEN_AXIOM`).
7. Every `Inductive`, `Ctor`, `Rec`, and `Quot` declaration in `DEPS` passes `sbir-inductive`:
   - `DEP_INDUCTIVE`: `val_node == NONE`, `np + ni` `Pi` binders ending in `Sort(u)`, `Prop` inductives require `u == 0`, unique constructor list, and large-elimination Prop guard (`num_ctors <= 1` and all fields of 1-ctor Prop inductives must live in `Prop`, allowing `Eq`/`False`/`And`/`Unit` and rejecting `Exists`/`Or`).
   - `DEP_CTOR`: `val_node == NONE`, parameter telescope, strict positivity + Lean `#14576` phantom-parameter guard + mutual inductive negative-cycle guard, canonical return head `Const(ind_id, [Param(0)..Param(k-1)])`, exact parameter `BVar`s, and canonical index `lbv <= np + nf`.
   - `DEP_REC`: `val_node == NONE`, recursor universe parameter count (`ind.num_uparams + 1` if large-elim, else `ind.num_uparams`), `num_minors == ind.aux2`, `num_motives >= 1`; when `ty_node` is a `Pi` telescope (and unconditionally in `D_DECL`), validates parameter telescope, primary motive universe & shape, minor premise count, index binders, major premise `Ind` application, and return `motive indices... major`.
   - `DEP_QUOT`: `val_node == NONE`, exact `num_uparams` and structural `Pi`/return signatures for `Quot` (`aux0=0`), `Quot.mk` (`aux0=1`), `Quot.lift` (`aux0=2`), and `Quot.ind` (`aux0=3`).

## 2a. Builtin designations (errata 1, 2026-11-27)

Before errata 1:

- `T_LIT_NAT` and `T_LIT_DYADIC` accepted a literal at **any** constant type. For example, `LitNat(5) : False` was accepted, which is a proof of `False`.
- `T_LIT_BITSTRING` accepted any head constant.
- `W_NAT_OP` never looked at the applied function. One opaque constant `c` could be claimed to reduce `c 6 7` both to `42` (MUL) and to `13` (ADD), giving `42 ≡ 13`.

Errata 1 ties these rules to **designated builtin constants**.

**Builtin dependency.** A `DEPS` record with `DEP_FLAG_BUILTIN` (`1 << 5`) set is a builtin. It must satisfy all of the following, or the certificate is rejected (`BadDecl`) before any step is read:

- `flags == DEP_FLAG_BUILTIN` (no other flag);
- `kind == DEP_AXIOM`, `val_node == NONE`, `num_uparams == 0`;
- `spec_len == 0`, `aux1 == 0`, `aux2 == 0`;
- `aux0` is a builtin id from the table below;
- no two builtins in one certificate share an id;
- `ty_node` is exactly the node shape given in the table. Here `N` is `Const(nat, [])`, where `nat` is the certificate's `BUILTIN_NAT` dependency, and `Type` is `Sort(Succ(Zero))`. Every id other than `BUILTIN_NAT` and `BUILTIN_DYADIC` requires a `BUILTIN_NAT` in the same certificate.

| `aux0` | Builtin | Required `ty_node` | Meaning |
|---|---|---|---|
| `1` | `BUILTIN_NAT` | `Type` | the natural numbers; `LitNat(n)` denotes `n` |
| `2` | `BUILTIN_BITSTRING` | `Pi(N, Type)` | `BitString(k)`, the bit strings of length `k` |
| `3` | `BUILTIN_DYADIC` | `Type` | the exact dyadic balls |
| `16 + op` (`op` = 1..15, except `LOG2`) | `BUILTIN_NAT_OP(op)` | `Pi(N, Pi(N, N))` | the `Nat` function computed by `W_NAT_OP` operation `op`; `BEQ` and `BLE` are **Nat-valued** (`0`/`1`), unlike Lean's `Bool`-valued `Nat.beq` |
| `26` (`16 + LOG2`) | `BUILTIN_NAT_OP(LOG2)` | `Pi(N, N)` | `log2` |

**Binding.**

- `T_LIT_NAT` requires `r1 == Const(nat, [])` for the `BUILTIN_NAT` dependency.
- `T_LIT_DYADIC` requires `r1 == Const(dy, [])` for `BUILTIN_DYADIC`.
- `T_LIT_BITSTRING` requires the head of `r1` to be `Const(bs, [])` for `BUILTIN_BITSTRING`.
- `W_NAT_OP` with operation `r2 = op` requires the application head of `lhs` to be `Const(d, [])`, where `d` is the `BUILTIN_NAT_OP(op)` dependency.
- A certificate without the required builtin gets `REJECT` for those steps.

**Trust assumption, which is new and reported.** A builtin has no value and no eliminator, so the only rules that give it meaning are the literal-typing and `W_NAT_OP` rules above. The assumption is that the model which interprets each builtin as the meaning in the table satisfies every rule. This is a paper argument and has not been formalised. Accepting receipts list `BUILTINS_V1` among their assumptions when the certificate declares any builtin.

## 3. Proof Step Kinds (`STEPS`, 48 B)

Each step `i` has `(kind, rule, level, ctx_id, r0..r7)`. Every step reference `p` inside `r0..r7` MUST satisfy `p < i` and `steps[p].level < steps[i].level`.

### 3.1 Typing (`kind = 1`)
Judgment produced by step `i`: `Γ ⊢ term : ty` (encoded in `(ctx_id, r0 = term, r1 = ty)`).

| Rule | Name | Operands | Soundness Condition |
|---|---|---|---|
| `1` | `T_SORT` | `r0=Sort(u), r1=Sort(Succ(u))` | `u` is a valid level and `r1` is `Sort(Succ(u))`. |
| `2` | `T_BVAR` | `r0=BVar(k), r1=ty` | `k < depth(Γ)`, and `ty` equals context entry `k`'s type shifted by `k + 1`. |
| `3` | `T_CONST` | `r0=Const(d, us), r1=ty, r2=s_inst` | `|us| == deps[d].num_uparams`; `s_inst` is `S_LEVEL_INST(deps[d].ty, us, ty)` (or `NONE` if `num_uparams == 0` and `ty == deps[d].ty`). |
| `4` | `T_APP` | `r0=App(f, a), r1=res_ty, r2=t_f, r3=t_a, r4=s_sub` | `t_f` proves `Γ ⊢ f : Pi(dom, cod)`; `t_a` proves `Γ ⊢ a : dom`; `s_sub` proves `S_INST(cod, a, res_ty)`. |
| `5` | `T_LAM` | `r0=Lam(dom, body), r1=Pi(dom, cod), r2=t_dom, r3=t_body` | `t_dom` proves `Γ ⊢ dom : Sort(_)`; `t_body` proves `(Γ, dom) ⊢ body : cod`. |
| `6` | `T_PI` | `r0=Pi(dom, cod), r1=Sort(imax(u,v)), r2=t_dom, r3=t_cod` | `t_dom` proves `Γ ⊢ dom : Sort(u)`; `t_cod` proves `(Γ, dom) ⊢ cod : Sort(v)`; `r1 = Sort(w)` with canonical `level_eq(w, IMax(u, v))`. |
| `7` | `T_LET` | `r0=Let(ty, val, body), r1=res_ty, r2=t_ty, r3=t_val, r4=t_body, r5=s_sub` | `t_ty` proves `Γ ⊢ ty : Sort(_)`; `t_val` proves `Γ ⊢ val : ty`; `t_body` proves `(Γ, let ty := val) ⊢ body : body_ty`; `s_sub` proves `S_INST(body_ty, val, res_ty)`. |
| `8` | `T_CONV` | `r0=e, r1=ty2, r2=t_e, r3=t_ty2, r4=c_eq` | `t_e` proves `Γ ⊢ e : ty1`; `t_ty2` proves `Γ ⊢ ty2 : Sort(_)`; `c_eq` proves `Γ ⊢ ty1 ≡ ty2`. |
| `9` | `T_PROJ_TYPE` | `r0=Proj(ind, field, s), r1=field_ty, r2=t_s` | `ind` is a verified 1-constructor non-Prop structure (`is_prop_ind == 0`), `field < num_fields`, `t_s` proves `Γ ⊢ s : ind_app`, and `field_ty` matches the instantiated field type. |
| `10` | `T_PROJ_PROOF` | `r0=Proj(ind, field, s), r1=field_ty, r2=t_s, r3=t_field_prop, r4=dep_proof_list_off, r5=dep_proof_list_len` | **Prop-structure soundness guard:** `ind` is a 1-constructor Prop structure (`is_prop_ind == 1`); `t_field_prop` proves `field_ty : Sort(0)`; and every earlier field `j < field` referenced by `field_ty` has an explicit typing step in `dep_proof_list` proving `field_ty_j : Sort(0)`. Data extraction from `Prop` (e.g. `Exists.fst`) is structurally impossible. |
| `11` | `T_LIT_NAT` | `r0=LitNat(_), r1=Const(nat, [])` | `nat` is the `BUILTIN_NAT` dependency (§2a). |
| `12` | `T_LIT_BITSTRING` | `r0=LitBitString(bs), r1=App(Const(bs_dep, []), LitNat(bit_len))` | `bs_dep` is the `BUILTIN_BITSTRING` dependency (§2a) and `bit_len` matches. |
| `13` | `T_LIT_DYADIC` | `r0=LitDyadic(_), r1=Const(dy, [])` | `dy` is the `BUILTIN_DYADIC` dependency (§2a). |

### 3.2 Reduction (`kind = 2`)
Judgment produced by step `i`: `Γ ⊢ lhs ~> rhs` (`r0 = lhs, r1 = rhs`).

| Rule | Name | Soundness Condition |
|---|---|---|
| `1` | `W_BETA` | `lhs = App(Lam(_, body), arg)`, `r2 = S_INST(body, arg, rhs)`. |
| `2` | `W_ZETA` | `lhs = Let(_, val, body)`, `r2 = S_INST(body, val, rhs)`. |
| `3` | `W_DELTA` | `lhs = Const(d, us)` where `d` is `Def` or `Thm` with `val_node != NONE`, `r2 = S_LEVEL_INST(val_node, us, rhs)`. |
| `4` | `W_PROJ_RED` | `lhs = Proj(ind, field, ctor_app)` where `ind` is non-Prop (`is_prop_ind == 0`), `ctor_app` is the structure's constructor applied to `np + nf` args, and `rhs` is argument `np + field`. |
| `5` | `W_IOTA_PLAIN` | **Non-indexed recursor (`ni == 0` strictly enforced!)**: checks `rec` spec has `ni == 0`, major is constructor `c` of `ind`, spine params == major params (node-for-node), universe args match (modulo eliminator level if large-elim), and `rhs` matches the instantiated minor rule. |
| `6` | `W_IOTA_IDX` | **Indexed recursor (`ni >= 1` strictly enforced — closes `KM-S5` class!):** checks `rec` spec has `ni >= 1`, `r6 = ctor_dep`, checks spine params == major params, checks constructor codomain instantiated at major `np + nf` args via `S_LEVEL_INST` + `S_INST` has head `ind` with exact matching universe args AND exact node equality between constructor result indices and recursor spine indices! |
| `7` | `W_QUOT_RED` | `Quot.lift f h (Quot.mk r a) ~> f a`. |
| `8` | `W_NAT_OP` | `lhs = App(..App(Const(d, []), a)..)` with `d` the `BUILTIN_NAT_OP(r2)` dependency (§2a) and literal arguments. Exact limbed `Nat` reduction for 15 total ops (`ADD`, `SUB`, `MUL`, `DIV`, `MOD`, `GCD`, `BEQ`, `BLE`, `POW`, `LOG2`, `LAND`, `LOR`, `XOR`, `SHL`, `SHR`) with `x / 0 = 0`, `x % 0 = x`, checked limb cap & budget. |

### 3.3 Conversion (`kind = 3`)
Judgment produced by step `i`: `Γ ⊢ lhs ≡ rhs` (`r0 = lhs, r1 = rhs`).

| Rule | Name | Soundness Condition |
|---|---|---|
| `1` | `C_REFL` | `lhs == rhs`. |
| `2` | `C_SYM` | `r2` proves `Γ ⊢ rhs ≡ lhs`. |
| `3` | `C_TRANS` | `r2` proves `Γ ⊢ lhs ≡ mid`, `r3` proves `Γ ⊢ mid ≡ rhs`. |
| `4` | `C_SORT_EQ` | `lhs = Sort(u)`, `rhs = Sort(v)`, canonical multi-pass `level_eq(u, v) == true`. |
| `5` | `C_WHNF` | `r2` proves `Γ ⊢ lhs ~> rhs`. |
| `6` | `C_CONG_APP` | `lhs = App(f1, a1)`, `rhs = App(f2, a2)`, `r2: f1 ≡ f2`, `r3: a1 ≡ a2`. |
| `7` | `C_CONG_LAM` | `lhs = Lam(d1, b1)`, `rhs = Lam(d2, b2)`, `r2: d1 ≡ d2`, `r3: (Γ, d1) ⊢ b1 ≡ b2`. |
| `8` | `C_CONG_PI` | `lhs = Pi(d1, b1)`, `rhs = Pi(d2, b2)`, `r2: d1 ≡ d2`, `r3: (Γ, d1) ⊢ b1 ≡ b2`. |
| `9` | `C_CONG_PROJ` | `lhs = Proj(ind, f, s1)`, `rhs = Proj(ind, f, s2)` with `is_prop_ind == 0`, `r2: s1 ≡ s2`. |
| `10` | `C_PROOF_IRREL` | `r2: Γ ⊢ lhs : P`, `r3: Γ ⊢ rhs : P`, `r4: Γ ⊢ P : Sort(u)` with `level_is_zero(u)`. |
| `11` | `C_EVAL` | Consumes verified `E_EVAL` step `r2` with the same `(lhs, rhs)`. Since errata 2 forces `lhs == rhs`, the conclusion is `rhs ≡ rhs`. |

### 3.4 Verified Substitution (`kind = 4`)
| Rule | Name | Soundness Condition |
|---|---|---|
| `1` | `S_INST` | Exact structural verification that `subst0(r0 = body, r1 = arg) == r2 (result)`. |
| `2` | `S_LEVEL_INST` | Exact structural verification that replacing universe params `0..k` in `r0` with level list `(r1, r2)` equals `r3`. |

### 3.5 Exact Binary / Dyadic VM (`kind = 5`)
| Rule | Name | Soundness Condition |
|---|---|---|
| `1` | `E_EVAL` | `r0 = lhs_node`, `r1 = rhs_lit_node`, **`lhs_node` structurally equal to `rhs_lit_node` (errata 2)**, `r2 = engine_id`, `r3 = pc_start`, `r4 = pc_len`, `r5 = step_limit`. Requires `engine_id` present in `ENGINE_TABLE` with `exact_integer == 1`, `1 <= step_limit <= header.step_budget`, executes `VM_CODE[pc_start .. pc_start + pc_len)` deterministically, and checks final register value equals `rhs_lit_node`. Overflow or budget exhaustion yields `INCONCLUSIVE`. |

**Errata 2 (2026-11-27).** `E_EVAL` certifies a computation: "the VM program `VM_CODE[pc_start .. pc_start + pc_len)` evaluates to the literal `rhs`".

- No SBIR term denotes a VM program, so nothing ties `lhs` to the program.
- Before errata 2, any closed `lhs` was accepted, and `C_EVAL` then concluded `lhs ≡ rhs` for unrelated terms. The shipped fixture `accept_bitvec256_clmul` asserted `LitBitString(0x57) ≡ LitNat(1)`.
- `lhs` must now be the same literal as `rhs`. The checkers compare structurally; for literals that means the same tag and identical content.
- A program's meaning as a proposition is established outside SBIR. In this repository that happens in Lean: `CertGoal.check_sound` with kernel `decide`.
- Binding `lhs` to a program term would need builtin designations for every VM opcode and type. The dyadic-ball operations are representation-dependent enclosures, not functions on a mathematical type, so that route is not taken.

### 3.6 Declarations (`kind = 6`)
| Rule | Name | Soundness Condition |
|---|---|---|
| `1` | `D_DECL` | `r0 = dep_id`, `r1 = typing step` (`[] ⊢ dep.ty_node : Sort _`), `r2 = typing step` (`[] ⊢ dep.val_node : dep.ty_node`, if `dep.val_node != NONE`). Rejects `DEP_FLAG_FORBIDDEN_AXIOM`, and for `DEP_INDUCTIVE`/`DEP_CTOR`/`DEP_REC`/`DEP_QUOT` enforces `check_decl_inductive` (requiring full recursor `Pi` telescope validation on `DEP_REC`). |

## 4. `SBIR_EXACT_VM_V1` Opcode Table (`VM_CODE`, 16 B)

Every instruction writes SSA register `dst` (`dst == local_pc`, strictly `src0 < dst`, `src1 < dst`):

| Opcode | Name | Semantics |
|---|---|---|
| `1` | `LOAD_NAT` | Load canonical `LIMBS` slice `(src0 = off, src1 = len)` as exact `Int` (`>= 0`). |
| `2` | `LOAD_NEG_INT` | Load canonical `LIMBS` slice as negative `Int` (`src1 > 0`). |
| `3` | `LOAD_BS` | Load `BITSTRINGS[src0]`. |
| `4` | `LOAD_DYADIC` | Load `DYADICS[src0]`. |
| `10..19` | `INT_ADD/SUB/MUL/DIV/MOD/POW/GCD/EQ/LT/LE` | Exact integer arithmetic (Lean total semantics for `DIV`/`MOD` by 0; `OVERFLOW` if limbs > `max_limbs`). |
| `20..29` | `BV_AND/OR/XOR/NOT/SHL/SHR/ADD/MUL/CLMUL/EQ` | Exact bit-string arithmetic on equal-width bit strings (`CLMUL` = carry-less polynomial multiplication over GF(2) mod $x^n$!). |
| `30..38` | `DY_ADD/SUB/MUL/SQR/NEG/LT/LE/STRICT_POS/CONTAINS_ZERO` | **Outwardly-rounded exact dyadic ball arithmetic**: error radius is always rounded UP (`ceil`) when aligning exponents or truncating limbs, guaranteeing soundness $[m_1 2^{e_1} \pm r_1 2^{re_1}] \star [m_2 2^{e_2} \pm r_2 2^{re_2}] \subseteq \text{out}$. `DY_LT(a, b)` is `true` iff `upper(a) < lower(b)` strictly as exact rationals. `DY_STRICT_POS(a)` is `true` iff `lower(a) > 0`. |
| `40..42` | `BOOL_NOT/AND/OR` | Exact boolean connectives (non-short-circuiting for deterministic step count). |
