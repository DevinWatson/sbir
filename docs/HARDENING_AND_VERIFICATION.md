# Hardening and Verification Audit (`lean-silicon-ir`)

This document provides an engineering audit of the five-tier hardening architecture for `lean-silicon-ir`, the `SBIR v1` binary trust boundary, and its multi-compiler verification stack.

It explicitly distinguishes between **what is machine-checked locally today** and **what is wired for Linux CI** (`coqc`, `kani`, `cbmc`, `ccomp`) so there is zero exaggeration of verification coverage.

---

## Verification Matrix: Local vs. Linux CI

| Artifact / Check | Tier | Local (Windows) | Linux CI (`ubuntu-latest`) |
|---|---|---|---|
| Rust `#![no_std]` `#![forbid(unsafe_code)]` workspace (`cargo test --workspace`) | Tier 1, 4 | Machine-checked | Machine-checked |
| `cargo clippy --workspace -- -D warnings` | Tier 1, 5 | Machine-checked | Machine-checked |
| `cargo +nightly miri test -p sbir-format` | Tier 3, 5 | Machine-checked (when nightly+miri installed) | Machine-checked |
| Lean 4.37 `lake build SiliconIR.Verify` + `#print axioms` audit | Tier 2, 5 | Machine-checked | Machine-checked |
| Strict ISO C99 micro-checker (`sbir_micro_gcc`, `sbir_micro_clang`) + `-fsanitize=undefined,address` | Tier 3, 5 | Machine-checked (GCC / Clang) | Machine-checked |
| Dual-vendor GPU zero-float IR check (`sbir_sm80.ll`, `sbir_gfx1100.hsaco`) | Tier 3 | Machine-checked (ROCm 6.4) | Optional / hardware-gated |
| Hostile paradox/bug suite (`sbir-mutants`, 63 tests) & Arena NDJSON corpus (20 tests) | Tier 4 | Machine-checked | Machine-checked |
| 4-way differential fuzzer (`fuzz/diff_fuzz.py --seed 42 --cases 1000`) | Tier 4, 5 | Machine-checked | Machine-checked |
| Multi-compiler quorum certifier (`quorum/sbir_quorum.py`) | Tier 5 | Machine-checked | Machine-checked |
| Rocq/Coq formalization (`formal/rocq/SBIR_v1.v`, 4-step abstract spec) | Tier 2 | Authored; checked in CI when `coqc` available | `coqc` + `coqchk` CI job |
| Kani / CBMC bounded model checking (bounded primitive/header harnesses) | Tier 3 | Authored; checked in CI on Linux | `cbmc` (`run_cbmc.sh`) / non-blocking `kani` CI job |
| CompCert `ccomp` C99 compilation | Tier 3 | Target-compatible ISO C99 | Optional `ccomp` CI hook |

---

## Tier 1: Frozen Micro-TCB (`sbir-format`, `sbir-core`, `sbir-inductive`)

- **Zero-dependency `#![no_std]` + `#![forbid(unsafe_code)]`:** The core checker crates have zero external Cargo dependencies and forbid `unsafe` Rust.
- **Inductive, Recursor, and Quotient Validation (`checker/sbir-inductive/src/lib.rs`):**
  - Strict positivity checking plus the Lean `#14576` nested phantom-parameter guard and mutual/nested cycle & non-canonical index guards.
  - Deterministic recursor type validation: checks recursor level parameters (motive universe + inductive parameters), parameter telescope, motive binder, minor premise count matching constructor count, major premise applying the inductive to parameters/indices, and the Prop/subsingleton large-elimination guard (allowing subsingleton `Prop` inductives such as `Eq`/`False`/`And`/`Unit` while rejecting non-subsingleton `Prop` large elimination such as `Exists`/`Or`).
  - Structural quotient declaration validation (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`) when `DEP_QUOT` is declared.
- **Arithmetic & Canonical Limb Hardening (`checker/sbir-core/src/bignat.rs`, `dyadic.rs`, `checker.rs`):**
  - Enforces canonical little-endian `u32` limb representation (rejects trailing zero limbs, malformed negative-zero encodings, and overflowing exponents).
  - Witness-checked `verify_divmod(a, b, q, r)` (`b != 0 && r < b && a == b*q + r`) and hardened `T_PROJ_PROOF`, `W_IOTA_IDX`, and `W_NAT_OP` edge-case handling (`REJECT` on division by zero / out-of-bounds / non-canonical limbs, `INCONCLUSIVE` on budget or limb overflow).

---

## Tier 2: Mechanized Metatheory & Arithmetic Soundness

- **Lean 4.37 (`Init`-only, zero Mathlib) (`lean/SiliconIR/Verify/`):**
  - `LevelSoundness.lean`: Formalizes SBIR v1 universe `Level` (`zero`, `succ`, `max`, `imax`, `param`), valuation `Level.eval`, and the `IMax`-branching equivalence checker `levelEq`, proving `levelEq_sound` with zero `sorry`, zero `ofReduceBool`, and zero `native_decide`.
  - `BigNatSoundness.lean`: Formalizes canonical `u32` limb arrays, core addition/multiplication/divmod/shift primitives (plus `clmul 0 b = 0` / `clmul a 0 = 0`), and canonicality preservation.
  - `SbirSoundness.lean`: Formalizes an **11-rule abstract subset** (no `T_CONV` or `W_BETA` yet) and pairs consistency claims with a kernel-checked `Nonempty` non-vacuity witness (satisfying the repository's Non-Vacuity Gate in `spec/THREAT_MODEL.md`).
  - `EvalVM/Soundness.lean`: Proves AST `DyExpr.evalBall` soundness (`CertGoal.check_sound` + `vmEnvOk_nonempty`), not the full `evalVM` bytecode loop or `DyExpr.compile` yet.
- **Independent Rocq/Coq Formalization (`formal/rocq/SBIR_v1.v`):**
  - Formalizes a **4-step minimal abstract specification** (NOT full Rust checker soundness; `consistency` is syntactic on that 4-step fragment) alongside universe levels and canonical `addLimbs`. Checked via `coqc` + `coqchk` in Linux CI.

---

## Tier 3: Memory Safety, ISO C99 Micro-Checker & Dual-Vendor Zero-Float GPU

- **Strict ISO C99 CompCert-Ready Micro-Checker (`checker/sbir-c99/`):**
  - Compiled independently with both `gcc` and `clang` using `-std=c99 -pedantic -Wall -Wextra -Werror`, and tested under `-fsanitize=undefined,address` (UBSan + ASan).
  - Designed to avoid compiler extensions and undefined behavior, making it compatible with CompCert (`ccomp`) and CBMC verification harnesses.
- **Rust Miri & Bounded Model Checking:**
  - `sbir-format` zero-copy wire parsing is tested under `cargo +nightly miri test -p sbir-format` to catch alignment, aliasing, or out-of-bounds UB.
  - CBMC (`-DSBIR_BMC_SMALL_BOUNDS` in `checker/sbir-c99/run_cbmc.sh`) covers bounded primitive & header harnesses only (NOT full `sbir_check_buffer`/`check_step`; 4/12 harnesses are non-symbolic unit tests). Kani (`checker/sbir-format/src/kani_proofs.rs`) covers `Sha256` (1-block), `parse_header`, and `parse_structural` (0-payload `DIR_END`), NOT `verify_merkle`, `validate_internals`, or `sbir-core`.
- **Dual-Vendor GPU Zero-Float Guarantee (`checker/sbir-gpu/`):**
  - Single-source pure-integer kernel (`sbir_gpu_core.h`) compiled to AMD ROCm `gfx1100` (`.hsaco`) and NVIDIA CUDA `sm_80` LLVM IR (`.ll`), verified to contain zero floating-point instructions (`fadd`, `fsub`, `fmul`, `fdiv`, `frem`, `fcmp`, `float`, `double`).

---

## Tier 4: Adversarial Testing, Corpus Expansion & Differential Fuzzing

- **Hostile Paradox & Bug Suite (`sbir-mutants`):** `63` adversarial test cases (`67/67` total workspace tests) targeting universe inconsistency, non-positive inductives, large-elimination bypasses, quotient unsoundness, non-canonical limbs, division by zero, malformed wire headers, and all 7 P0 exploit classes.
- **Expanded Kernel Arena NDJSON Suite (`arena/tests/`):** `20` tests exercising `sbir-cli --arena` exit-code contract (`1` Reject / `2` Inconclusive/Declined; structural pre-screen, never `0` Accept).
- **4-Way Differential Fuzzer (`fuzz/diff_fuzz.py`):** Generates deterministic mutated and synthesized `.sbir` inputs (`--seed 42 --cases 1000`) and fails (`exit 1`) on any C99/C++ crash or verdict mismatch across Rust, C99, C++ host, and Python (Python declining an unimplemented typing rule is not counted as a mismatch).

---

## Tier 5: Multi-Compiler Cryptographic Quorum & Consumer GPU SDC Defense

- **Quorum Certifier (`quorum/sbir_quorum.py`):**
  - Discovers and executes checker implementations built with distinct toolchains and languages:
    1. `rust_sbir_cli` (`rustc` / LLVM) — **full** SBIR v1 checker
    2. `c99_micro_gcc` (GCC strict ISO C99) — **full** SBIR v1 checker
    3. `c99_micro_clang` (Clang strict ISO C99) — **full** SBIR v1 checker
    4. `python_sbir_ref` (Python 3 interpreter) — **partial** evaluator (`E_EVAL`/`C_EVAL`/`C_REFL`/`W_NAT_OP`, returns `INCONCLUSIVE` on typing steps)
    5. `cpp_host_ref` (MinGW / GCC `g++` C++17) — **partial** evaluator (returns `INCONCLUSIVE` on typing steps)
    6. Optional `hip_gpu` (AMD ROCm `sbir_hip_host` + `sbir_gfx1100.hsaco` via `--with-hip-gpu`) — **partial** evaluator (returns `INCONCLUSIVE` on typing steps)
  - Counts `c99_micro_gcc` + `c99_micro_clang` as **1 codebase family** (`c99_micro`) toward `--min-quorum`, requires zero `ACCEPT`/`REJECT` splits across deciding checkers, and rejects unanimous `INCONCLUSIVE` (`exit != 0`).
  - Emits deterministic content-addressed receipts (`*.receipt.json`, schema v2) binding `sbir_sha256`, `sbir_bytes`, `header_merkle_root` (header bytes `40..72`), `decl_digest` (bytes `72..104`), every participating `checker_sha256` (and `hsaco_sha256`), and `receipt_sha256`.
  - `verify-receipt` checks `sbir_sha256` and **re-runs every recorded CPU checker** available locally on the shipped input (failing on any verdict change, unanimous `INCONCLUSIVE`, or fewer agreeing implementation families than `min_quorum`; `--integrity-only` skips re-execution).
- **Consumer GPU Silent Data Corruption (SDC) Defense:**
  - Consumer GPUs (such as the AMD RX 7900 XTX) lack hardware ECC memory. Under `--with-hip-gpu`, `sbir_quorum.py` requires `cpu_gpu_mismatches == 0` (per-step host vs. GPU lockstep comparison) AND requires the GPU aggregate verdict to match the unanimous CPU quorum. Any mismatch aborts certification with a non-zero exit code.
