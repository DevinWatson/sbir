# Changelog

## Unreleased — 2026-11-28 (Phase 20: Local Multi-Model Scaling — `sbir-spine` v3, Arena 39/39, 60-Module Strict Layer-5, Out-of-Core `sbir-spine-stream`)

- **Track A (`tools/sbir-spine/` v3 semantic compression, 0 added TCB LoC):**
  - Ported hypothesis-permutation theorem quotienting (Pass 2B, `90` permuted theorems merged on the full `53,718`-decl slice), added deep normalization Pass 3B/3C (`Eq.rec`/`ndrec`/`recOn`/`ndrecOn` on `Eq.refl`, `congrArg` on `Eq.refl`, `Function.comp`, `Prod.fst/snd (Prod.mk)`, `Proj` on ctor args: `4,473` firings), binder-name-insensitive Pass 5 alpha hash-consing, root-guarded smart monomorphic inlining (Pass 5C, `205,782` exprs saved vs unguarded root inlining), and `--all-roots`.
  - Full `53,718`-decl slice (`--all-roots`): `7,442,599 -> 7,177,175` exprs (`-3.57%`), `405.3 MB -> 391.2 MB` (`-3.49%`, first config below raw bytes). Verified `con-ron --verified` `exit 0` on both structurally valid twins (`challenge_fixed.ndjson`: `9,482` decls; `challenge_simplified.ndjson`: `9,603` decls / `971,484` exprs). `21/21` Rust tests PASS, `0` Clippy warnings.
- **Track B (`checker/sbir-cli/src/arena_kernel.rs`, `arena/`):**
  - Added context-aware `infer_type`, `whnf`, and `def_eq` caches (never caching exhausted-fuel outcomes) plus independent single-motive recursor type and computation-rule reconstruction.
  - Expanded Arena test suite to **`39/39` PASS** (`10 accept_* -> 0`, `25 invalid_* -> 1`, `4 decline_* -> 2`) and `76/76` checker workspace tests PASS (`0` Clippy warnings on Rust 1.85 and 1.100).
  - Accepts real Lean 4 RH export `ai_slop.ndjson` (`352` decls, `exit 0` in `1.89 s`) and independently verifies the first `268` real `Init` declarations of `challenge_rooted.ndjson` and `compact_rooted_v2.ndjson` before honestly declining (`exit 2`) at decl `269` (`Lean.Syntax`, nested inductive `Array Lean.Syntax`).
- **Track C (`scripts/mine_duplicate_lemmas.py`, `spine_bench/deep_rewrite/{batch5,batch6}/`):**
  - Added cross-file structural duplicate-lemma miner `scripts/mine_duplicate_lemmas.py` (`2,159` built-`.olean` RH source files / `21,951` theorem/lemma decls scanned -> `66` cross-file clusters: `20` exact, `13` same-proof, `7` skeleton, `26` near; `544` heuristic recoverable lines).
  - Scaled strict kernel-verified Layer-5 `.lean` compression (`scripts/verify_layer5_strict.py`) from 40 to **`60/60` disjoint `STRICT_PASS` RH modules** (`batch5`: `10/10`, `-10.38%` lines; `batch6`: `10/10`, `-15.05%` lines; 60-module total across `282` public decls: `9,586 -> 7,040` lines `-26.56%`, `8,647 -> 6,356` code lines `-26.49%`, `558,072 -> 433,417` bytes `-22.34%`, `0` mismatches, `0` warnings, `100%` `public import` preservation).
- **Track D (`tools/sbir-spine-stream/`, `.github/workflows/ci.yml`, 0 added TCB LoC):**
  - Built standalone `#![forbid(unsafe_code)]`, zero-external-crate Rust 1.85 out-of-core disk-backed streaming compactor (`<= 16 GB` configurable RAM budget) with lossless 16-byte-aligned binary `.sbirpack` archive (`395.5 MB -> 126.1 MB`, `3.14x` smaller, SHA-256 byte-for-byte NDJSON roundtrip).
  - `12/12` Rust tests PASS on Rust 1.85 and 1.100, `0` Clippy warnings, wired into `.github/workflows/ci.yml`.
  - Verified `con-ron --verified` `exit 0` on valid `289`-decl (`152.12 MiB` RSS) and `1,812`-decl (`47.43 MiB` RSS) slices; `5,000,000`-line streaming prefix scan on the `61.57 GiB` `solution.ndjson.zst` ran at `52,730 lines/s` with **`63.30 MiB` peak compactor RSS** (`63.09 MiB` final-quarter median).

## Unreleased — 2026-11-28 (Phase 19: `SBIR v2` Core, Arena CIC Kernel, 40-Module Strict Layer-5, 3/3 Blocking CI)

- **`SBIR v2` Mathlib-Completeness Kernel Rules (`checker/sbir-format/`, `checker/sbir-core/`, `checker/sbir-mutants/`):**
  - Added `MAGIC_V2` (`b"SBIR\0\0v2"`), `VERSION_V2 = 2`, `SbirBuilder::new_v2()`, and strict `v1`/`v2` version isolation (100% backward compatible with all 14 `v1` `.sbir` certificates).
  - Implemented `C_ETA_FUN`, `C_ETA_STRUCT` (1-ctor non-`Prop` structures), `W_DELTA_LOCAL`, `C_CONST_EQ`, `BUILTIN_NAT` inductive bridge (`BUILTIN_BOOL`/`FALSE`/`TRUE`/`NAT_ZERO`/`NAT_SUCC`, `W_NAT_ZERO`, `W_NAT_SUCC`, `W_IOTA_NAT`, `Bool`-valued `BEQ`/`BLE`), and `T_PROJ_PROOF`-gated `Prop`-struct `W_PROJ_RED`/`C_CONG_PROJ`.
  - Added 7 positive + adversarial `v2` test suites in `checker/sbir-mutants/src/v2_suite.rs` (`74/74` checker workspace tests PASS, `0` Clippy warnings, `#![no_std]` clean, Miri `0` UB; Rust TCB LoC `8,237` raw / `7,560` code excluding `kani_proofs.rs`).
- **Lean 4 `lean4export` NDJSON CIC Kernel Checker (`checker/sbir-cli/src/arena_kernel.rs`, `arena/`):**
  - Upgraded `sbir-cli --arena` from a structural pre-screen to a `#![forbid(unsafe_code)]`, zero-external-crate Lean 4 CIC kernel checker (universe `IMax` engine, bidirectional `infer_type`, `whnf` + height-ordered `def_eq` with proof irrelevance and function/structure eta, non-mutual inductives with strict positivity/universe/large-elim checks, quotients, fail-closed `DECLINE (2)` on unsupported features/custom axioms/fuel exhaustion).
  - Expanded Arena test suite to **`28/28` PASS** (`6 accept_* -> 0`, `18 invalid_* -> 1`, `4 decline_* -> 2`); accepts real Lean 4 export `propIdA.ndjson` (`exit 0`) and fails closed (`exit 2`, `StepBudgetExceeded`) on large RH slices.
- **Strict Layer-5 RH `.lean` Scaling (`spine_bench/deep_rewrite/{batch3,batch4}/`):**
  - Scaled strictly kernel-verified `community-rh` compression via `scripts/verify_layer5_strict.py` from 20 to **`40/40 STRICT PASS`** (`batch3`: `10/10`, `-31.06%` lines; `batch4`: `10/10`, `-21.78%` lines; 40-module total across `255` public decls: `8,270 -> 5,891` lines `-28.77%`, `7,469 -> 5,334` code lines `-28.58%`, `495,719 -> 374,458` bytes `-24.46%`).
- **3/3 Blocking GitHub Actions CI (`checker/sbir-format/src/kani_proofs.rs`, `.github/workflows/ci.yml`):**
  - Refactored Kani harnesses to `6/6` CI-safe proofs (`7m 04s` total, `2.54 GB` peak RSS under GitHub's 7 GB Ubuntu runner), upgraded `actions/checkout@v4 -> @v6`, and removed `continue-on-error: true` from the `kani` job.

## Unreleased — 2026-11-28 (Phase 18: CI Green, GPU Re-Cert, `SBIR v2` & Formal Upgrades, Strict Layer-5)

- **CI Differential Fuzzer Fix (`checker/sbir-c99/sbir_micro.c`):**
  - Invalid VM opcode in `eval_vm` now returns `SBIR_REJECT(SBIR_CODE_VM_BAD_PROG)` matching Rust (`sbir-core`), fixing `fuzz/diff_fuzz.py --seed 42 --cases 1000` case `#590` (`0` crashes, `0` Rust/C99/C++/Python mismatches across all 1,000 mutated certificates).
- **Live RX 7900 XTX GPU Re-Certification (`checker/sbir-gpu/`, `receipts/`, `bench/`):**
  - Rebuilt hardened ROCm 6.4 `sbir_gfx1100.hsaco`, `sbir_hip_host.exe`, and `sbir_host_ref.exe` (CUDA `sm_80` verified `0` FP ops).
  - Re-certified `13/13` quorum receipts with `--with-hip-gpu` across all 6 checkers (`0` disagreements; `verify-receipt` `13/13` PASS).
  - Re-ran live 10,000-cert GPU benchmark (`bench/results_rx7900xtx.json`): `71.979 ms` end-to-end (`42.796 ms` kernel), `138,928.8 certs/s` (`2.38x` vs 1T CPU), `cpu_gpu_mismatches = 0`.
- **`SBIR v2` Draft Specification & Formal Verification Upgrades:**
  - Added [`spec/SBIR_v2_SPEC.md`](spec/SBIR_v2_SPEC.md) specifying the 8 Mathlib-completeness extensions (`C_ETA_FUN`, `C_ETA_STRUCT`, `BUILTIN_NAT` inductive bridge, `W_DELTA_LOCAL`, `C_CONST_EQ`, `Prop`-struct projections, mutual/nested inductives, and term-to-bytecode `E_EVAL` binding).
  - **Lean 4.37 (`lean/SiliconIR/`):** Upgraded `Verify/SbirSoundness.lean` with `T_CONV`, `W_BETA`, `DefEq`, `defEq_sound`, `checkTrace_sound`, `checkTrace_consistent`; upgraded `EvalVM/Soundness.lean` with bytecode stack-VM soundness (`DyExpr.compile_evalVM`, `DyExpr.evalVM_compile_sound`); all 27 audited theorems in `AxiomAudit.lean` + `Verify.lean` depend only on `{propext, Classical.choice, Quot.sound}`.
  - **Coq 8.18 (`formal/rocq/SBIR_v1.v`):** Upgraded to executable `checkTrace`, `term_eqb` level checks, `DefEq` (`T_CONV`/`W_BETA`), `checkTrace_sound`, `checkTrace_consistent`, `validTrace_sound`, `consistency`, `sbirCtxOk_nonempty` — `coqc` + `coqchk` PASS (`0` axioms, `0` `Admitted`).
  - **CBMC (`checker/sbir-c99/cbmc_harness.c`, `run_cbmc.sh`):** Added `harness_check_buffer_symbolic` and `harness_bitstring_word_overflow` (`14/14` harnesses `VERIFICATION SUCCESSFUL` with `--unwinding-assertions`).
  - **Kani (`checker/sbir-format/src/kani_proofs.rs`):** Added `kani_validate_internals_symbolic_level_record` (exhaustive over all `2^128` 16-byte level records) and `kani_verify_merkle_section0_mismatch_panic_free` (symbolic `decl_digest` Leaf 0 hashing + symbolic mismatched section-0 digest rejection).
- **Strict Layer-5 Kernel Verifier & 20-Module RH Scaling (`scripts/verify_layer5_strict.py`):**
  - Built a strict Lean 4.37 meta probe comparing every public declaration against original `.olean`s (`ConstantInfo` kind, `levelParams`, `Meta.isDefEq` + structural `Expr` equality on `type`, structural `Expr` equality on `defnInfo.value`, `@[simp]`/`instance`/`protected`, exact `public import` preservation, `0` unused-tactic warnings, standard axioms only).
  - Repaired `group_a` + `group_b` (`10/10` STRICT PASS) and compressed 10 additional fat `community-rh` modules in `batch2/` (`10/10` STRICT PASS): **20/20 STRICT PASS** (`187` public decls, lines `5,115 -> 3,569` `-30.22%`, code lines `4,594 -> 3,224` `-29.82%`, bytes `308,425 -> 225,332` `-26.94%`).
- **Interactive Motion-Graphics Artifact:** Added [`docs/RHProofCompression.jsx`](docs/RHProofCompression.jsx) (single-file Claude-sandbox-compatible 7-act React + Canvas + SVG interactive artifact grounded strictly in verified receipts).

## Unreleased — 2026-11-27 (soundness corrections after adversarial review)

- `sbir-cli --arena`:
  - It never accepts any more. It used to accept exports whose theorem values were never type-checked, including `theorem bad : False := Prop`.
  - It now rejects:
    - duplicate names and universe-arity errors;
    - forward references, which also catches cyclic expressions;
    - missing fields and `isProp` flags that contradict the type.
  - It derives `isProp` from the type.
  - It declines unknown record kinds instead of skipping them.
  - It lists non-standard axioms in its message.
  - It lowers shared subterms once, and declines deep terms instead of overflowing the stack.
  - There are now 20 arena tests, with `arena/run_tests.sh`.
- `ref-checker/sbir_ref.py`:
  - It validates records: levels, bit strings, dyadics, nodes (including loose-bvar counts and structural hashes), deps (including the statement digest), VM flags, contexts and steps.
  - It checks the header's `level_budget` and `max_ctx_depth`.
  - VM registers are now typed.
  - It returns `INCONCLUSIVE` for any rule or opcode it does not implement.
  - It rejects out-of-range references instead of crashing.
- GPU / host C++ core (`checker/sbir-gpu/kernels/sbir_gpu_core.h`):
  - `validate_sbir_buffer` now runs record validation ported from `view.rs`: levels, bit strings, dyadics, nodes (including loose-bvar counts and structural hashes), deps (including the statement digest), VM flags, contexts and steps.
  - It bounds-checks the `E_EVAL` right-hand-side literal, whose unchecked read caused a segfault.
  - Typing, `S_INST`, `S_LEVEL_INST`, `T_PROJ_PROOF`, `W_IOTA_IDX` and `D_DECL` steps, which it checks only for shape, now return `INCONCLUSIVE` (code 103) instead of `ACCEPT`.
  - The HIP and CUDA runners validate on the host before uploading.
- **Errata 1 — builtin designations** (spec/RULE_TABLE_v1.md §2a). This is a format and soundness change in Rust, C99, the GPU core and Python.
  - Fixes two exploits:
    - `LitNat 5 : False` (`T_LIT_NAT` and `T_LIT_DYADIC` accepted any constant type) was accepted by Rust and C99.
    - `42 ≡ 13` (`W_NAT_OP` ignored the applied function) was accepted by Rust.
  - New dep flag `DEP_FLAG_BUILTIN` (bit 5). `DEP_FLAGS_VALID_MASK` is now `0x3F`.
  - Builtin ids in `aux0`: `NAT` = 1, `BITSTRING` = 2, `DYADIC` = 3, and `16 + op` for the 15 `Nat` operations.
  - Builtin deps are validated before any step: each must be a bodyless, parameter-free axiom with the exact type shape, and each id may appear only once.
  - The literal-typing rules and `W_NAT_OP` bind to the builtins.
  - C99's `T_LIT_BITSTRING` now checks `bit_len`.
  - Receipts gain `uses_builtins_v1`, and the CLI lists `BUILTINS_V1` among the assumptions.
  - New `SbirBuilder::add_builtin`.
  - Tests:
    - `w_nat_op_binds_to_builtin_head`;
    - `t_lit_nat_requires_builtin_nat`;
    - `t_lit_dyadic_and_bitstring_require_builtins`;
    - `malformed_builtins_rejected`;
    - `regression_w_nat_op_head_unbound_42_eq_13`.
  - Two older negative tests now use a builtin `Nat`.
- **Errata 2 — `E_EVAL` left-hand side** (spec/RULE_TABLE_v1.md §3.5). Changed in Rust, C99, the GPU core and Python.
  - `lhs` must be structurally the same literal as `rhs`. Before, any closed term was accepted, and `C_EVAL` then concluded `lhs ≡ rhs` for unrelated terms.
  - `sbir-cli emit-fixtures` now emits `lhs == rhs`.
  - 16 mutant tests were updated to pass `rhs` as `lhs`. The `bv0` closedness test is unchanged.
  - New test: `regression_e_eval_lhs_unbound`.
  - Python's closedness check read tuple index 5 (field `c`) instead of 6 (`lbv`). Fixed.
- **Receipts, schema v2** (`quorum/sbir_quorum.py`):
  - `verify-receipt` now re-runs every recorded CPU checker on the byte-identical input and fails on any changed verdict or a short quorum. Before, it re-ran nothing and accepted forged receipts. `--integrity-only` keeps the old check, labelled as such.
  - `certify` records every checker's verdict, lists the checkers that decline, and fails on an ACCEPT/REJECT split.
  - The 14 inputs ship in `receipts/inputs/`, and the export script now keeps that folder.
  - The v1 receipts moved to `receipts/superseded-20261127/` with a README; 11 of 14 fail re-checking.
  - CI and `verify_all.ps1` certify `receipts/inputs/` with `--min-quorum 3` and re-check the committed receipts.
- **CI** (`.github/workflows/ci.yml`):
  - Rust 1.85 is pinned for tests and Clippy (`rust-version = "1.85"` in the workspace), with nightly used only for Miri.
  - Clippy is clean under `-D warnings`. Behaviour-preserving lint fixes in `sbir-format` and `sbir-core`; two style lints are allowed with reasons in trusted arithmetic.
  - Fixtures and Lean certificates must match `receipts/inputs/` byte for byte.
  - UBSan uses `-fno-sanitize-recover=all`.
  - The fuzzer finds Linux binaries.
  - CBMC runs the documented per-harness invocation through `checker/sbir-c99/run_cbmc.sh`.
  - Coq and CBMC gate the workflow; Kani runs in its own non-blocking job.
- `fuzz/diff_fuzz.py`: a Python `INCONCLUSIVE` on a rule it does not implement no longer counts as a mismatch.
- CI and `scripts/verify_all.ps1`:
  - They run every arena test by file-name prefix.
  - They certify the quorum only on the certificates inside Python's subset.
- **Rust TCB & Wire Hardening (`checker/`, Phase 17 P0):**
  - Closed all 7 `False` exploits (`T_PROJ_TYPE`/`T_PROJ_PROOF`, unbound `LVL_PARAM` in `DEPS`, `W_IOTA_PLAIN`/`W_IOTA_IDX` IH checking, `sbir-inductive` minor premises & `Quot.lift`/`Quot.ind` & `DEP_FLAG_IS_PROP_IND` & `DEP_DEF` positivity unfolding, `DEPS` DAG ordering & `D_DECL` enforcement).
  - Included `header.decl_digest` in Merkle Leaf 0 (`view.rs`, C99, GPU, Python, `SbirEmit.lean`, `diff_fuzz.py`).
  - Fixed `sbir-cli --arena` `Sort u` inductive false reject (`PUnit`/`PEmpty`/`PLift`) and JSON depth/UTF-8 guards.
  - Rust workspace tests: `67/67` PASS (`3` in `sbir-format`, `63` in `sbir-mutants`, `1` in `sbir-cli`); exact TCB LoC (`checker/{sbir-format,sbir-core,sbir-inductive}/src/*.rs`): `7,848` raw (`7,424` non-blank, `7,161` non-blank/non-comment).
- **C99, Python, GPU, Quorum & `PolicyGate` Hardening (Phase 17 P0/P1):**
  - Fixed C99 `SBIR_T_APP`, `SBIR_W_IOTA_IDX`, `uint64_t` bitstring word-count overflow, `check_rec_ctor_levels`, and `SBIR_T_PROJ_PROOF`.
  - `quorum/sbir_quorum.py`: maps `c99_micro_gcc` + `c99_micro_clang` to one `c99_micro` family for `--min-quorum` and rejects unanimous `INCONCLUSIVE`.
  - `PolicyGate.lean`: rejects `opaqueInfo`, `@[extern]`, `@[csimp]`, `Lean.ofReduceNat`, and traverses `iv.all` and `rv.rules` RHS.
- **`sbir-cas`, `sbir-spine` & CI Hardening (Phase 17 P1):**
  - `tools/sbir-cas/` (`13/13` tests): fixed `#` infinite loop, `}}` depth desync, Lean 4.37 starters, `where`/`match |`, added `module_name` to CAS key and transitive `SBIR-EXPORT-v1` closure hashing (`4/4` rebuilds on `baseScale := 3 -> 7`, `3.47x` speedup on proof-body edit).
  - `tools/sbir-spine/` (`17/17` tests): fixed `passes.rs`, `compact_big.rs` (`level_hc`, `--roots` `protected`, `pass4_inline_round`), `ir.rs`, `emit_lean.rs`, and `hybrid_lean.rs`.
  - `.github/workflows/ci.yml`: fixed ASan/UBSan (`exitcode=99`), Miri `--component rust-src`, `coqchk` + `Print Assumptions`, and all 7 Lean executables + `SiliconIR.Verify` axiom audit.
- README & Docs: claims, formal verification scope, quorum scope, and TCB LoC aligned with actual code and receipts.

All notable changes to `lean-silicon-ir` are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - 2026-11-26

### Added

#### Core SBIR v1 Format & Checkers
- **Binary Wire Format (`spec/SBIR_v1.md`, `checker/sbir-format`):** Zero-copy, 16-byte-aligned flat binary `.sbir` v1 container with SHA-256 content-addressed dependency digests, `BitString` (including carry-less `CLMUL`), canonical little-endian `u32` limbed `Nat`/`Int`, and exact dyadic balls `(m, mExp, err, errExp)`.
- **Untrusted Sidecar (`.sbview`):** Alpha-invariant separation stripping binder names, macro scopes, docstrings, and source spans outside the Core SHA-256 Merkle root.
- **Zero-Dependency `#![no_std]` Rust Checker (`checker/sbir-core`, `checker/sbir-inductive`, `checker/sbir-cli`):** `#![forbid(unsafe_code)]` micro-TCB (`7,848` raw LoC / `7,161` code LoC after P0 hardening) with strict positivity, Lean `#14576` phantom-parameter guard, recursor/quotient validation, Prop/subsingleton large-elimination guard, and `lean4export` v3.1+ NDJSON `--arena` pre-screen (`1` Reject / `2` Inconclusive or Declined).
- **Clean-Room Reference & Strict ISO C99 Checkers:** Independent Python 3 verifier (`ref-checker/sbir_ref.py`) and CompCert-ready strict ISO C99 micro-checker (`checker/sbir-c99/`) compiled with both GCC and Clang under `-std=c99 -pedantic -Wall -Wextra -Werror` and UBSan/ASan.

#### Dual-Vendor Zero-Float GPU Verification
- **Single-Source Pure-Integer GPU Kernel (`checker/sbir-gpu/kernels/sbir_gpu_core.h`):** Targets AMD ROCm HIP (`gfx1100` `.hsaco`), NVIDIA CUDA (`sm_80` LLVM IR `.ll`), and portable Host C++ (`sbir_host_ref.cpp`) with verified zero floating-point instructions.
- **Consumer GPU SDC Defense:** Per-step host-vs-GPU lockstep comparison (`cpu_gpu_mismatches = 0`) integrated into `quorum/sbir_quorum.py --with-hip-gpu`.

#### Lean 4.37 (`v4.37.0-rc1`) Frontend, Lowering & Mechanized Proofs
- **Primitives, EvalVM & Lowering (`lean/SiliconIR/`):** `Init`-only Lean 4.37 library (`Primitives`, `EvalVM`, `Lower`, `Examples`), `silicon-emit`, and `silicon-lower` with `PolicyGate` blocking `sorryAx`, `Lean.ofReduceBool`, Lean 4.37 `_native.native_decide.ax_*`, `Lean.trustCompiler`, `unsafe`/`partial`, and `@[implemented_by]`.
- **Mechanized Metatheory (`lean/SiliconIR/Verify/`):** 26 Lean 4.37 kernel-proved theorems (`LevelSoundness`, `BigNatSoundness`, `SbirSoundness`, `EvalVM.Soundness`) paired with `Nonempty` non-vacuity witnesses, plus an independent Rocq/Coq specification (`formal/rocq/SBIR_v1.v`).

#### Tiers 1–5 Hardening & Verification
- **Tier 1–3:** 52 Rust workspace tests (including 42 hostile paradox/soundness mutants in `sbir-mutants`), Rust Miri (`0` UB on `sbir-format`), Kani and CBMC bounded model checking harnesses, and C99 UBSan/ASan validation.
- **Tier 4–5:** Kernel Arena NDJSON test cases (`arena/tests/`), 1,000-case 4-way differential fuzzer (`fuzz/diff_fuzz.py --seed 42 --cases 1000`), and multi-compiler quorum receipts (`quorum/sbir_quorum.py`, `receipts/*.receipt.json`; Rust + C99 check full typing/conversion steps, while Python & C++/GPU are partial evaluators returning `INCONCLUSIVE` on typing steps).

#### Phase 7 Industrial Compiler Pipeline (0 LoC TCB)
- **RFC-004 Specification (`docs/rfcs/RFC-004-industrial-compiler-pipeline.md`):** Defines the five-guardrail parallel formalization pipeline outside the TCB.
- **`tools/sbir-opt/` (`sbir-opt`):** Zero-external-dependency untrusted LTO DAG compactor (`optimize`: reachability DCE, hash-consing, `C_REFL` compaction) and millisecond `.sbih` interface contract extractor/differ (`iface`, `iface-diff`).
- **`lean/SiliconIR/Pipeline/` (`silicon-pipeline`):** Typed `SymGraph` extractor, frozen `.sbprof` elaboration profile differ (`ElabProfile`), and header-only stub generator (`HeaderStub`) mechanically blocked from crossing `PolicyGate`.
- **`scripts/merge_train.py`:** Pure Python 3 stdlib 3-gate speculative binary-bisect merge train (`Gate 0` interface/profile contract check, `Gate 1` binary-bisect integration, `Gate 2` cryptographic quorum commit gate).

#### Community & Arena Packaging
- **Upstream RFCs (`docs/rfcs/RFC-001`..`RFC-005`):** Drafted for `leanprover/lean4`, including `RFC-005` (Consumer-Hardware Incremental Compilation & Proof-Irrelevance Early Cutoff).
- **Kernel Arena Container (`arena/Dockerfile`, `arena/README.md`, `arena/checker.json`):** Multi-stage offline Linux container for `sbir-cli --arena` (`10/10` Linux `x86_64` tests PASS).
- **Release Readiness Gate (`scripts/check_release_readiness.ps1`):** Automated local audit for community files, zero external Cargo dependencies, axiom/sorry hygiene, and JSON validity.

#### Formal Verification Closure, Proof-Spine Compression & Incremental CAS (Phases 8–16, `0` LoC TCB)
- **Multi-Prover Verification (`docs/FORMAL_VERIFICATION_RECEIPTS.md`):** Coq 8.18.0 `coqchk` (`9/9` closed on a 4-step minimal abstract spec), CBMC (`12/12` bounded primitive/header C99 harnesses under `-DSBIR_BMC_SMALL_BOUNDS`), Kani 0.68.0 (`3/3` Rust wire harnesses for `Sha256`, `parse_header`, `parse_structural`).
- **`tools/sbir-spine/` (`collapse`, `collapse-big` v2.1, `hybrid-shrink`, `rh-audit`):** 16-byte compact `lean4export` NDJSON proof-spine compressor verified by stock unmodified `con-ron` on the full `1.065B`-expr RH export (`1.065B -> 0.997B` exprs, `61.57 -> 53.4 GiB` raw, `1.246M -> 311k` thms in v1, `11,184` non-pinned defs merged in v2).
- **`tools/sbir-cas/`, `lean/SiliconStrictDeps.lean`, `scripts/silicon_build.py`:** Zero-external-crate SHA-256 content-addressed store, `.sbih` structural-interface early cutoff (`4.0x` live Lean 4.37 speedup, `17.52x` synthetic 1,000-module DAG benchmark), and `Expr.getUsedConstants` import blast-radius auditing.
- **Surface `.lean` Compression (`lean/SiliconHammerShrink.lean`, `scripts/grh_stage12_deep.py`, `scripts/premise_hammer_shrink.py`, `scripts/pareto_proof_minimizer.py`):** Cycle-safe chapter merging (`3.12x` live Lean 4.37 compile speedup), unused-import pruning, Pareto tail auditing, and compiler-gated mathematical proof rewriting.
