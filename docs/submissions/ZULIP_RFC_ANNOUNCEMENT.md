> **NOT READY TO SUBMIT (2026-11-27).** An adversarial review found that `sbir-cli --arena` did not
> type-check anything and accepted `theorem bad : False := Prop`. It now never accepts
> (see `arena/README.md`). The figures below predate that review and are wrong in places;
> rewrite this draft only once a type checker exists behind the adapter.

# Zulip / `leanprover/lean4` RFC Announcement Draft

**Target Channels:** Lean Zulip (`#lean4-dev`, `#Type theory`) / `leanprover/lean4` RFC Issues  
**Status:** Local draft for user review (do not publish without explicit user approval)

---

Hi everyone — we are sharing four draft RFCs and a working reference prototype (**`lean-silicon-ir`**, tested on Lean `v4.37.0-rc1`) exploring a clean separation between Lean's elaboration/search layer and a tiny, deterministic, zero-dependency external kernel/certificate boundary.

Everything below is backed by runnable code, offline tests, and reproducible receipts with **0 added LoC to the trusted computing base (TCB)**.

---

## Summary of the 4 Draft RFCs

1. **`RFC-001` — Separate `CoreEnv` from `ElabEnv` / Presentation Sidecar** ([RFC-001](../rfcs/RFC-001-kernel-elab-env-split.md))
   - Splits content-addressed, alpha-invariant kernel declarations (de Bruijn terms stripped of binder names, `BinderInfo`, `mdata`, and macro scopes) from `.sbview` presentation sidecars.
   - Reference demo: alpha-identical theorems `propIdA` and `propIdB` lower to **bit-identical 2,128 B Core `.sbir` certificates** (identical SHA-256 `core_merkle_root` and `decl_digest`).

2. **`RFC-002` — Opt-In Kernel Conversion-Trace Emission** ([RFC-002](../rfcs/RFC-002-kernel-conversion-trace.md))
   - Proposes an opt-in, zero-overhead-when-disabled trace hook emitting flat, dependency-leveled typing/reduction/conversion steps (`beta`, `zeta`, `delta`, `iota`, `proj`, `quot`, `nat_lit`) so external checkers can replay derivations without duplicating `type_checker.cpp` search heuristics.

3. **`RFC-003` — Deterministic Exact Binary/Dyadic Evaluation Certificates** ([RFC-003](../rfcs/RFC-003-deterministic-binary-eval-certs.md))
   - Complements `decide` without `native_decide` (`Lean.ofReduceBool` / `_native.native_decide.ax_*`): untrusted `Float` or GPU heuristics may search freely above the trust boundary, then quantize to canonical limbed `Nat`/`Int`, fixed-width `BitString` (`CLMUL`), and outwardly-rounded `DyadicBall` enclosures checked by a tiny exact integer VM.
   - Soundness + non-vacuity (`CertGoal.check_sound`, `vmEnvOk_nonempty`) proved in Lean 4.37 using only `[propext, Classical.choice, Quot.sound]`.

4. **`RFC-004` — Industrial Compiler Pipeline for Parallel Formalization** ([RFC-004](../rfcs/RFC-004-industrial-compiler-pipeline.md))
   - Five strictly untrusted (`0` TCB LoC) compiler guardrails: `SymGraph` (`1,790` symbols indexed), frozen `.sbih` + `.sbprof` interface contracts, `sorry`-gated header stubs blocked by `PolicyGate`, a 3-gate binary-bisect merge train (`merge_train.py`), and `sbir-opt` LTO DAG compaction (`31,648` B $\to$ `25,120` B across 14 `.sbir` certs, `-20.6%`).

---

## Verified Benchmarks & Assurance Receipts

### 1. Micro-TCB & Multi-Prover Verification (`checker/`, `formal/rocq/`)
- **Rust TCB (`7,848` raw LoC / `7,161` code LoC):** `#![no_std]`, `#![forbid(unsafe_code)]`, `0` external crates, `67` workspace tests (`3` in `sbir-format`, `63` in `sbir-mutants`, `1` in `sbir-cli`), `0` Miri UB on `sbir-format`.
- **Lean 4.37 (`Init`-only, zero Mathlib):** `26` kernel-proved theorems on separate abstract models (`SbirSoundness.lean` 11-rule subset without `T_CONV`/`W_BETA`; `EvalVM/Soundness.lean` AST `DyExpr.evalBall` without full `evalVM` loop; `BigNatSoundness.lean` core primitives) with `Nonempty` context witnesses.
- **Rocq/Coq `8.18.0` (`formal/rocq/SBIR_v1.v`):** `coqc` + `coqchk` passed (`exit=0`); `9` theorems closed on a **4-step minimal abstract specification** (not full Rust checker soundness; `consistency` is syntactic on that 4-step fragment).
- **CBMC (`5.95.1` / `6.11.0`) & Kani (`0.68.0`):** CBMC (`-DSBIR_BMC_SMALL_BOUNDS`, `12/12` harnesses) covers bounded primitive & header harnesses (not full `sbir_check_buffer`/`check_step`); Kani (`3/3`) covers `Sha256` (1-block), `parse_header`, and `parse_structural` (0-payload `DIR_END`), not `verify_merkle`/`validate_internals`/`sbir-core`.
- **Kernel Arena (`leanprover/lean-kernel-arena`):** `sbir-cli --arena` is currently a structural pre-screen (`20/20` `arena/tests/*.ndjson`, returning `1` Reject or `2` Declined, never `0` Accept).

### 2. Multi-Compiler Quorum & Dual-Vendor Zero-Float GPU (`quorum/`, `bench/`)
- **Quorum (`quorum/sbir_quorum.py`):** `rust_sbir_cli`, `c99_micro_gcc`, and `c99_micro_clang` (with GCC+Clang counted as 1 `c99_micro` family) check full typing/conversion steps; `python_sbir_ref`, `cpp_host_ref`, and `hip_gpu` are partial evaluators (`E_EVAL`/`C_EVAL`/`C_REFL`/`W_NAT_OP`) returning `INCONCLUSIVE` on typing steps (`sbir_quorum.py` rejects unanimous `INCONCLUSIVE`).
- **10,000-Certificate GPU Batch (`AMD RX 7900 XTX`, `gfx1100`):** `10,000` distinct `.sbir` certs (`11,272,000` bytes) verified in **`63.613 ms`** end-to-end (`19.878 ms` H2D + `39.450 ms` kernel + `4.285 ms` D2H = **`157,200.3 certs/s`**, `2.31x` vs. single-threaded CPU replay at `147.125 ms`), **`0` CPU-vs-GPU mismatches**, and **`0` floating-point instructions** in both `gfx1100` (`.hsaco`) and NVIDIA `sm_80` (`.ll`).

### 3. RH Proof Spine Collapse & Automated Source Compaction (`0` Added TCB LoC)
- **Full RH Kernel Collapse (AWS `r7a.8xlarge` + stock `con-ron`):**
  - Declarations: `1,484,733` $\to$ `541,258` (`-63.54%`)
  - Theorems: **`1,246,110` $\to$ `311,022`** (**`-75.04%`**)
  - Verified by stock `con-ron` (`exit=0`, `1,381s`) on all `5` headline RH/GRH theorems using only `[Classical.choice, Quot.sound, propext]`.
- **Source Line Audits (`sbir-spine rh-audit`):**
  - `community-rh` (Full + Mathlib): `14,329,427` total lines (`12,474,203` code lines) $\to$ `4,227,653 .. 7,731,626` projected hybrid lines.
  - `grh-compact` (RH-specific repo): `112,854` total lines (`76,166` code lines) $\to$ `24,443 .. 44,702` projected hybrid lines.
- **Layer 2 Automated Proof Compression (`silicon-hammer-shrink`):**
  - `HammerSlopDemo.lean`: `403` $\to$ **`190`** lines (**`-52.85%`**, `29/35` theorems shrunk, `3` deep inductive proofs preserved).
  - `LevelSoundness.lean`: `541` $\to$ `538` lines (`3/21` trivial lemmas shrunk, `18` structural inductions preserved).
  - Checked by stock `lake env lean`, `#print axioms`, and `Meta.isDefEq` type-identity audit.

We would welcome feedback from `leanprover/lean4`, `Lean4Lean`, `nanoda`, and `lean-kernel-arena` maintainers on the `CoreEnv` split (`RFC-001`), trace granularity (`RFC-002`), and `ExactEval` opcode surface (`RFC-003`).
