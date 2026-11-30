# 5× Gemini 4 Neon (High) Adversarial Review of `lean-silicon-ir`

**Date:** `2026-11-27`  
**Audit Method:** 5 independent, read-only `gemini-4-neon-high` adversarial reviewers assigned strictly disjoint scopes (`adv-tcb-soundness`, `adv-formal-c99-gpu`, `adv-spine-correctness`, `adv-cas-surface-lean`, `adv-arch-claims-rfc`). Zero files were modified during the audit.

---

## Executive Verdict

The audit exposed **major soundness, verification, and tooling failures across every layer of the prototype stack**, alongside a clear picture of what *does* hold up:

- **What actually holds up:**
  1. The upstream RH `lean4export` NDJSON outputs produced by `tools/sbir-spine` (`compact_big.rs`) were checked by **stock unmodified `con-ron` (`exit=0`)** — by the de Bruijn criterion, `con-ron`'s acceptance of those specific outputs stands regardless of bugs in `sbir-spine`.
  2. The core Rust exact-arithmetic primitives in `checker/sbir-core` (`BigNat`/`verify_divmod`, `BitString::clmul_mod`, `DyadicBall` outward-rounded interval ops & overflow → `Inconclusive`, `level.rs` IMax splitting, `sha256.rs`) survived adversarial inspection cleanly.
- **What is broken (must be fixed before claiming soundness, formal verification, or production usability):**
  1. **The frozen Rust micro-TCB (`checker/`) is unsound:** **7 independent `False` derivations** (including a 0-axiom, 0-inductive, `D_DECL`-passing exploit) plus trivial receipt forgery (`header.decl_digest` excluded from `core_merkle_root`) and a false reject on valid Lean 4 `Sort u` inductives (`PUnit`/`PEmpty`/`PLift`).
  2. **The formal verification & BMC receipts are largely vacuous or non-covering:** Coq's `consistency` theorem is syntactically vacuous (`checkTrace_sound` is missing and false); Lean's `SbirSoundness` omits `T_CONV` and `W_BETA` (its `interp` stays "consistent" even with `Type : Type`); `EvalVM/Soundness` proves 0 theorems about `evalVM`/`DyExpr.compile`; CBMC tests 0% of `sbir_check_buffer`/`check_step` (4/12 harnesses have zero `nondet` inputs); Kani tests 0-payload `DIR_END` without `verify_merkle` or `validate_internals`.
  3. **The C99 checker has 3 critical bugs** (two `False`-accepting soundness bugs in `SBIR_T_APP` and `SBIR_W_IOTA_IDX`, plus a `uint32_t` bit-length wraparound OOB read), and **CI silently passes ASan/UBSan failures** (`rc=1 <= 2`).
  4. **`sbir-cas` / `silicon_build.py` Early Cutoff is unsound & DoS-vulnerable:** Direct-only dep hashing already caused a **live false cache hit** in `incremental_bench_report.json` (`CasTop`/`CasApp` skipped on `baseScale := 3 -> 7`); `sbir-cas.exe` enters an **infinite loop + OOM crash on any `#` character** (`31/68` files in `grh-compact-deep`); `}}` desyncs brace depth and swallows entire file tails; multiple valid Lean 4.37 constructs (`where`, `public`, `match |`, `let`) bypass `.sbih`.
  5. **`grh_stage12_deep.py` produces broken Lean code** (confirmed concrete type/scope errors in `grh-compact-deep`), and **Layer-5 `group_a`/`group_b` verification had blind spots** (missed a public `def` body change `haveI -> letI` in `MatrixRegular.lean`, deleted `public import`s in 7/10 files, `0/10` `.sbih` preservation, and `2.14×` compile slowdown in `group_b`).
  6. **`RFC-001`..`RFC-005` have severe Lean 4 core mismatches & stale claims:** `SBIR v1` lacks function η, structure η, `Nat` lit ↔ inductive bridge, local `let` unfolding, `Const` universe congruence, and `Prop`-struct `Proj` reduction; `RFC-005` overlooks that Lean 4 already `mmap`s `.olean` compact regions, already has a `module` system (`4.24+`), and already has `Elab.async` parallel elaboration.

---

## 1. Rust Micro-TCB Soundness & Wire Format (`adv-tcb-soundness`)

### CRITICAL (7 Independent `False` Derivations)
1. **`T_PROJ_TYPE` ignores claimed type `st.r[1]`; `T_PROJ_PROOF` ignores `field_idx` & `dp.r[0]`** (`checker/sbir-core/src/checker.rs:491-526, 527-633`): `[] ⊢ Proj(S, 0, s) : False` and `[] ⊢ Proj(And, 0, h) : False` are ACCEPTED in 1 step; repeating `[] ⊢ True : Sort 0` bypasses the `Exists` guard.
2. **Unbound `LVL_PARAM` in `DEPS` + `T_SORT` → 0-axiom, 0-inductive, `D_DECL`-passing `False`** (`checker/sbir-format/src/view.rs:623-628, 799-824`; `checker.rs:299-359, 1490-1530`): Neither `view.rs` nor `D_DECL` checks `lv.a < dep.num_uparams`, letting a 0-param `U := Sort(Param 0)` collapse `Sort 1` into `Sort 0` via `toU.{1}` / `fromU.{0}` and equate `True ≡ False` via `C_PROOF_IRREL`.
3. **`W_IOTA_PLAIN` & `W_IOTA_IDX` drop recursive induction hypotheses** (`checker.rs:847-858, 1024-1035`): Both reduce `Rec ... (Ctor params fields)` to `minor fields[0..nf]`, omitting recursive IH arguments → `True ≡ False` via `Nat.rec` + `C_PROOF_IRREL`.
4. **`sbir-inductive` leaves recursor minor premises & `Quot.lift`/`Quot.ind` premises unchecked** (`checker/sbir-inductive/src/lib.rs:573-578, 597-721, 824-851`): Non-`NODE_PI` `rec.ty_node` returns `Ok(())`; minor premise types `n.a` are never checked; `Quot.lift`/`Quot.ind` only check `is_pi`.
5. **Inductive `DEP_FLAG_IS_PROP_IND` omission & subsingleton `_ => {}` fallthrough** (`lib.rs:115-129, 192-219, 544-545`): Omitting the flag gives `BoolP : Prop` large elimination while `C_PROOF_IRREL` equates `BoolP.t ≡ BoolP.f`; `_ => {}` accepts concrete `Type` fields (`Nat`, `List Nat`) on 1-ctor Prop large-elim inductives.
6. **Non-positive inductive via `DEP_DEF` unfolding & unchecked recursive args** (`lib.rs:390-392, 403-433, 501`): `def F := Bad -> False; inductive Bad | mk : F -> Bad` passes strict positivity because `DEP_DEF` is not unfolded; recursive `Const(ind_id, _)` skips uniform-parameter & universe checks.
7. **`DEPS` lacks DAG ordering, mandatory `D_DECL`, and non-empty `val_node` for `Def`/`Thm`** (`view.rs:799-824`, `checker.rs:30-104, 1490-1530`, `sbir-cli/src/main.rs:41-46`): `T_CONST` trusts `DEPS[d]` without `D_DECL(d)`; `DEPS[0]` self-proves `False`; `val_node == NONE` passes `D_DECL`; `DEP_AXIOM` with `flags = 0` emits `"assumptions": []`.

### HIGH / MEDIUM
8. **[HIGH] Receipt forgery — `header.decl_digest` (`bytes[72..104]`) is excluded from `core_merkle_root`** (`view.rs:84-85, 193-232`, `checker.rs:95-103`): Overwriting `bytes[72..104]` on any accepted `.sbir` forges an `ACCEPT` receipt for any target theorem digest with the identical Merkle root.
9. **[HIGH] `sbir-cli --arena` falsely REJECTS valid Lean 4 `Sort u` inductives (`PUnit`/`PEmpty`/`PLift`) + DoS** (`arena_ndjson.rs:80-201, 637-669, 771-852`): `level_nonzero` returns `None` → sets `is_prop = true` → `sbir-inductive` rejects `LVL_PARAM != LVL_ZERO`; unmemoized `Max` DAG gives $2^{256}$ blowup; unbounded JSON parser recursion causes stack overflow; `parse_str` corrupts non-ASCII UTF-8; `bvar: u32::MAX` overflows `idx + 1`.
10. **[MEDIUM]** `W_DELTA` & `check_rec_ctor_levels` skip universe-arity checks; `S_LEVEL_INST` wraps `list_off + ls.a` (`subst.rs:276`); `view.rs:155` truncates `u64 as usize` on 32-bit targets; `vm.rs` drifts from `spec/RULE_TABLE_v1.md` on signed `VM_INT_DIV`/`MOD` and immediate vs. register `VM_BV_SHL`/`SHR`.

---

## 2. Formal Proofs, CBMC/Kani, C99/GPU Divergences & `PolicyGate` (`adv-formal-c99-gpu`)

- **[CRITICAL] Coq `consistency` is syntactically vacuous & `checkTrace_sound` is missing/false** (`formal/rocq/SBIR_v1.v:4-8, 253-264, 301-347, 392-400`): Only 4 `SbirStep` constructors; only `StepSort` produces `JHasType` (always `TSort (LSucc u) ≠ TEmpty`); `term_eqb` ignores universe levels so `checkTrace_sound` is false; advertised `verifyDivMod`, `neg_sound`, `add_sound`, `checkTrace_sound` do not exist.
- **[CRITICAL] Lean `SbirSoundness` omits `T_CONV` & `W_BETA`; `interp` misses Girard's paradox** (`lean/SiliconIR/Verify/SbirSoundness.lean:64-131, 362-370`): Only 11 rules, syntactic `defEq` disconnected from `hasType`, `interp` sets `.sort/.lam/.const => True` (adding `Type : Type` stays "consistent").
- **[HIGH] `EvalVM/Soundness.lean` never verifies `evalVM` or `DyExpr.compile`** (`EvalVM/Soundness.lean:3-6, 198-217, 339-392`): `evalVM`, `evalLoop`, `stepOp`, and `DyExpr.compile` appear in 0 theorems; 20+ of 31 `VmOp` opcodes omitted. `BigNatSoundness.lean` only proves `clmul 0 b = 0` and `clmul a 0 = 0`.
- **[CRITICAL] CBMC verifies 0% of the C99 proof checker; 4/12 harnesses are non-symbolic unit tests** (`checker/sbir-c99/cbmc_harness.c:52-206, 279-301`, `sbir_micro.h:25-29`): `sbir_check_buffer`, `check_step`, `check_e_eval`, `nodes_struct_eq`, `check_subst`, `validate_builtins`, `bs_clmul`, `bignat_gcd`, `bignat_pow_u32` are never called; `#ifdef CBMC` caps BigNat to 1×8-bit limb; `-DSBIR_BMC_SMALL_BOUNDS` shrinks production caps (`4096→8`, `512→8`).
- **[HIGH] Kani verifies 0-payload `DIR_END` without `verify_merkle` or `validate_internals`** (`checker/sbir-format/src/kani_proofs.rs:7-67`).
- **[CRITICAL] 3 C99 soundness/memory bugs (`checker/sbir-c99/sbir_micro.c`):**
  - `SBIR_T_APP` (`:2377-2385`) overwrites `eqa`, dropping argument typechecking → proves `False`.
  - `SBIR_W_IOTA_IDX` (`:2637-2665`) never checks `rhs_id` or constructor indices → proves `False`.
  - `words = (blen + 31u) / 32u` (`:1178, 1970`) wraps to `0` for `blen ∈ [0xFFFFFFE1, 0xFFFFFFFF]`, causing OOB read up to index `134,217,727` in `bs_clmul`.
- **[HIGH] Cross-checker splits & `PolicyGate` bypasses:**
  - C99 checks `rec->flags & ALLOWS_LARGE_ELIM` while Rust checks `ind.flags` (`sbir_micro.c:2277` vs `checker.rs:1179`) — breaks every lowered large-elim `W_IOTA_IDX`.
  - Python (`sbir_ref.py:345-360`) omits `DEP_FLAG_FORBIDDEN_AXIOM` rejection; C99/Python/GPU omit inductive positivity; `E_EVAL` splits on `NODE_LIT_DYADIC`/`BITSTRING`; `sbir_hip_host.cpp:180` loops infinitely on `step.level == 0xFFFFFFFF`; `sbir_quorum.py` counts GCC+Clang of the same C file as 2 checkers and exits `0` on unanimous `INCONCLUSIVE`.
  - `PolicyGate.lean` (`:4, 21-23, 55, 63-92`) lets `partial def` (`opaqueInfo`, `isUnsafe = false`), `@[extern]`, `@[csimp]`, and `Lean.ofReduceNat` pass, and skips mutual `iv.all` & `rv.rules` RHS traversal.

---

## 3. Proof-Spine Compressor (`tools/sbir-spine/`) (`adv-spine-correctness`)

- **[CRITICAL] 5 silent typing/corruption bugs in `passes.rs`, `ir.rs`, `emit_lean.rs`:**
  - `passes.rs:352-400`: `build_perm_adapter` never instantiates universe params in `dup_orig_doms` → unbound `LevelNode::Param`.
  - `passes.rs:531-570`: `pass2_canonical_dedup` only checks 1-hop `refs_group` and sorts by `proof_size` → creates 2-hop circular proof cycles.
  - `passes.rs:884-897`: `pass4_inline` rewrites only `d.val` then unconditionally kills theorems still referenced inside `d.ty` (`Subtype.mk`, `Fin.mk`).
  - `passes.rs:981-1045`: `pass5_cse` fabricates `Sort(0)` (`Prop`) as `LetE` type annotations for non-syntactic-`ForallE` terms.
  - `ir.rs:1229-1486`: `from_ndjson` drops all `inductive.recs` and `opaque` decls, misattaches mutual ctors, and silently stubs missing decls as `Prop`.
  - `emit_lean.rs:357-358`: `LitBitString` silently emits `(0#bit_len)` and `LitDyadic` silently emits `(0 : Int)`; `App(f, Sort u)` emits invalid syntax (`:248-344`); ctor emitter causes variable capture (`:458-501`); `Opaque` downgraded to `axiom`.
- **[HIGH] `compact_big.rs` & `hybrid_lean.rs` flaws:**
  - `--roots` without `--challenge` aren't marked `protected` (`compact_big.rs:5222-5260`).
  - `pass4_inline_round` (`:3040-3168`) sets `inline_mask` on theorems referenced by `Def`/protected callers, leaving them permanently stuck, blocking callers via the anti-chain filter (causing v2's `+79,504` surviving thms), and double-counting `pass4_inlined_thms`.
  - Missing level hash-consing leaks `2.76M–5.12M` duplicate exprs (`86.6%–88.6%` duplicate levels).
  - `ExprHashCons` (`:3664, 4022-4041`) includes binder `NameId` + `BinderInfo`, blocking cross-theorem alpha-DAG sharing.
  - `hybrid_lean.rs` (`rh-audit`) double-counts reductions by multiplying by the kernel theorem ratio (`0.7504`) and marks every `by simp`/`by omega`/`by ring`/`by linarith` as a duplicate body (`:788-791`).

---

## 4. `sbir-cas`, Early Cutoff, `grh_stage12_deep.py` & Layer-5 Rewrites (`adv-cas-surface-lean`)

- **[CRITICAL] Direct-only dep hashing breaks transitive Lean exports — confirmed live in `incremental_bench_report.json:163-209`:** Changing `CasBase.baseScale := 3 -> 7` falsely gave `CasTop` and `CasApp` `skipped_cas_hit` (masked by `silicon_build.py:631` asserting `rebuilt_count >= 2` instead of `== 4`).
- **[CRITICAL] Infinite loop + OOM crash in `sbir-cas.exe` on ANY `#` character** (`tools/sbir-cas/src/sbih.rs:351-364, 402-408`): `is_ident_start('#') == true`, `is_ident_continue('#') == false` → `i` never advances; confirmed live hang on `VerifyCasApp.lean` and affects **31/68** files in `grh-compact-deep`.
- **[CRITICAL] `}}` double-delimiter depth desync swallows file tails** (`sbih.rs:276-293, 520-525`): Valid Lean `{a : {x : Nat // x = x}}` leaves `depth >= 1` forever, swallowing all subsequent `def`s into `<PROOF>` (confirmed live: `KernelRing.lean` `0/75` thms stripped).
- **[CRITICAL] Valid Lean 4.37 false-cache-hit exploits preserving `.sbih`:** `where` auxiliary `def` (`w2.aux`), missing starters (`public`, `meta`, `include`, `omit`, `run_cmd`), depth-0 `|` in `match` inside theorem types (`sbih.rs:648`), and `let` inside theorem types (`silicon_build.py:280-289`). Also Rust `sbir-cas` and Python `silicon_build.py` produce completely different hashes on the same file (`d231b1f5...` vs `27389d24...`), and `cas.rs:21-46` omits `module_name` from the CAS key.
- **[HIGH] `grh_stage12_deep.py` breaks compilation of `grh-compact-deep`:** Concrete broken files verified in `E:\lean-silicon-ir-grh-compact-deep\`: `lintegral_iwasawa` (`unknown identifier 'hw'` + dropped 10 section params), `weak_transference` (type error capturing `Λ`), `norm_gaussianTheta_functional_equation` (unbound `t`), `84` dangling `omit ... in` directives, ASCII-only `IDENT_RE` truncating Unicode identifiers (`volÔ`, `c₀`), and leaked `noncomputable`/`set_option`.
- **[CRITICAL] `verify_group_b.py` missed a real public `def` body change & has 5 blind spots:** Public `def GlobalTheory.OppRad.S` (`MatrixRegular.lean:71`) changed `haveI` → `letI` while reporting `kernel_signatures_match: true`; `Meta.ppExpr` hides binder info/attributes/kind; `group_a` has no verification script; **7/10** rewritten modules deleted `public import`s (breaking downstream modules); `0/10` preserved `.sbih`; `group_b` compile time **doubled (`2.14×` slower: `30.92s → 66.20s`)**.
- **[MEDIUM]** `premise_hammer_shrink.py:675-677` fails open (`if rc != 0: return True, []`) if the axiom probe fails to compile.

---

## 5. Architecture, RFCs, Claims & CI (`adv-arch-claims-rfc`)

- **[CRITICAL] `SBIR v1` cannot express real Lean 4 / Mathlib proofs (`spec/RULE_TABLE_v1.md`):** Missing function η, structure η, `Nat` literal ↔ `Nat.zero`/`Nat.succ` bridge, `String` literals, local `let` unfolding (`W_DELTA_LOCAL`), `Const` universe congruence, `Prop`-struct `Proj` reduction, and mutual/nested inductives; Errata 2 reduced `C_EVAL` to a tautology `rhs ≡ rhs`; explicit 48B/step traces explode to multi-TB on Mathlib/RH (contradicting `RFC-005:102`'s "$O(1)$ streaming memory" claim).
- **[HIGH] `RFC-004`/`RFC-005` mischaracterize stock Lean 4 internals:** Lean 4 already `mmap`s `.olean` compact regions via OS page cache, already has a `module` system (`4.24+`) separating `.olean` from `.olean.private`, and already has `Elab.async` parallel elaboration; `silicon-strict-deps`'s `142×–343×` number is an artifact of `import Init` and `Expr.getUsedConstants` cannot detect elaboration-only imports (macros, notations, tactics, `@[simp]`).
- **[CRITICAL] CI silently passes ASan/UBSan failures (`.github/workflows/ci.yml:57-64`):** Sanitizer failure exits `1`, which satisfies `test "$rc" -le 2`!
- **[HIGH] Additional CI & doc bugs:**
  - Miri step (`ci.yml:21,31`) lacks `--component rust-src` and uses unpinned `nightly`.
  - `ci.yml:75-78` skips axiom audit of `SiliconIR.Verify` (18 theorems) and skips 5/7 Lean executables; `coqc` runs without `coqchk`.
  - `fuzz/diff_fuzz.py:345-379` ignores C99/C++ crashes & false accepts and hashes Merkle leaf 0 wrong.
  - `scripts/silicon_build.py:23` crashes on Linux (`import ctypes.wintypes` at top level, contradicting `RFC-005:165`).
  - Stale docs: `RFC-002..005` and `FORMAL_VERIFICATION_RECEIPTS.md` still claim unanimous 6-way quorum (impossible since Python/GPU return `INCONCLUSIVE` on typing steps); TCB LoC is `6,548` raw (`5,904` non-blank), not `4,897` (`+34%`); `CLAUDE_ARTIFACT_RH_DECOMPOSITION_PLAN.md` inverts Track A/B labels; broken GitHub links to `.gitignore`d `spine_bench/` and `*.sbirpack`.

---

## Prioritized Remediation Roadmap

| Priority | Scope | Action |
|---|---|---|
| **P0 (Immediate — Soundness & Security)** | `checker/sbir-core`, `sbir-inductive`, `sbir-format`, `sbir-c99` | Close all 7 Rust `False` exploits, all 3 C99 bugs (`SBIR_T_APP`, `SBIR_W_IOTA_IDX`, `(blen+31)/32` overflow), include `header.decl_digest` in Merkle leaf 0, fix `Sort u` inductive false reject, and add adversarial regression mutants for every single exploit in `sbir-mutants`. |
| **P0 (Immediate — CI Honesty)** | `.github/workflows/ci.yml`, `fuzz/diff_fuzz.py` | Set `ASAN_OPTIONS=exitcode=99 UBSAN_OPTIONS=exitcode=99:halt_on_error=1` with exact verdict assertions; add `rust-src` + pinned nightly for Miri; audit `SiliconIR.Verify` and build all 7 Lean exes in CI; fail `diff_fuzz.py` on C99/C++ crashes/mismatches and fix `rehash_sbir`. |
| **P1 (Early Cutoff & `sbir-cas`)** | `tools/sbir-cas/`, `scripts/silicon_build.py` | Fix `#` infinite loop and `}}` depth desync immediately; hash **transitive** exported `.sbih` closure (or build on Lean 4's native `module` `.olean` interface instead of a fragile lexical regex); include `module_name` in CAS key; guard `ctypes.wintypes` for Linux. |
| **P1 (Formal Verification Honesty)** | `formal/rocq/SBIR_v1.v`, `lean/SiliconIR/Verify/`, `cbmc_harness.c`, `kani_proofs.rs`, `docs/` | Either extend Lean/Coq/CBMC/Kani to cover real `T_CONV`/`W_BETA`/`check_step`/`verify_merkle`, OR explicitly narrow every doc/README/RFC claim to state the exact verified subset (no vacuous "full soundness" claims). |
| **P2 (Compressors & Verification)** | `tools/sbir-spine/`, `scripts/grh_stage12_deep.py`, Layer-5 verifier | Fix the 5 `passes.rs`/`ir.rs`/`emit_lean.rs` bugs and `compact_big.rs` level hash-consing + `inline_mask` stall; replace `Meta.ppExpr` in Layer-5 verifier with `Meta.isDefEq` + exact `ConstantInfo` kind/value/attribute/import preservation; gate `grh_stage12_deep.py` on actual `lake build`. |
