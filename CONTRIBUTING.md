# Contributing to `lean-silicon-ir`

Thank you for your interest in contributing to `lean-silicon-ir`. This repository follows `leanprover/lean4` community conventions and enforces a strict binary trust boundary between untrusted frontend/compiler tooling and the frozen micro-TCB.

## Licensing

All contributions to `lean-silicon-ir` are dual-licensed under:

- **Apache License, Version 2.0** ([LICENSE-APACHE](LICENSE-APACHE))
- **MIT License** ([LICENSE-MIT](LICENSE-MIT))

By submitting a contribution, you agree that your work will be dual-licensed under `Apache-2.0 OR MIT` without any additional terms or conditions, matching `leanprover/lean4` community norms.

## RFC Process

Architectural changes affecting the Lean 4 kernel/elaboration boundary, conversion-trace emission, binary/dyadic evaluation certificates, or parallel compiler pipeline tooling must be proposed and discussed via an RFC in [`docs/rfcs/`](docs/rfcs/):

- [RFC-001: Separate Core Kernel Environment from Elaboration and Presentation Extensions](docs/rfcs/RFC-001-kernel-elab-env-split.md)
- [RFC-002: Opt-In Kernel Conversion-Trace Emission for Zero-Search External Certificates](docs/rfcs/RFC-002-kernel-conversion-trace.md)
- [RFC-003: Deterministic Exact Binary/Dyadic Evaluation Certificates as a Sound Alternative to `native_decide`](docs/rfcs/RFC-003-deterministic-binary-eval-certs.md)
- [RFC-004: Industrial Compiler Pipeline for Parallel Formalization](docs/rfcs/RFC-004-industrial-compiler-pipeline.md)

New RFCs should follow the same structure (Motivation, Proposal, Trust Boundary / TCB Impact, Compatibility, and Verification Plan).

## Strict Trusted Computing Base (TCB) Rules

Changes to Layer 3 (`checker/`) or Layer 2 (`spec/`) are held to the following invariants:

1. **`#![no_std]` and `#![forbid(unsafe_code)]`:** Core checker crates (`sbir-format`, `sbir-core`, `sbir-inductive`) must remain `#![no_std]` and `#![forbid(unsafe_code)]`.
2. **Zero External Cargo Dependencies:** Neither `checker/` nor `tools/sbir-opt/` may depend on external crates.io packages. Only local workspace path dependencies are permitted.
3. **Zero Floating-Point Arithmetic in Core or GPU Checkers:** Core `.sbir` semantics, Rust/C99/Python checkers, and HIP/CUDA kernels (`checker/sbir-gpu/kernels/sbir_gpu_core.h`) must contain zero floating-point types or instructions (`fadd`, `fsub`, `fmul`, `fdiv`, `frem`, `fcmp`, `float`, `double`). Floating-point may suggest in untrusted Layer 0/1 search, never certify.
4. **Non-Vacuity Gate for Lean Soundness Theorems:** Every mechanized consistency or soundness theorem in `lean/SiliconIR/Verify/` must be free of `sorryAx`, `Lean.ofReduceBool`, `native_decide` (`_native.native_decide.ax_*`), and `Lean.trustCompiler`, and must pair consistency claims with a kernel-checked `Nonempty` non-vacuity witness.
5. **Zero TCB LoC for Layer 1 / Phase 7 Tools:** Industrial pipeline tooling (`tools/sbir-opt/`, `lean/SiliconIR/Pipeline/`, `scripts/merge_train.py`) must remain strictly outside the TCB (`0` LoC added to `checker/`) and must never bypass `PolicyGate`.

## Local Verification & Test Commands

Run the full Tier 1–5 verification suite (Rust tests, `#![no_std]`, Miri, Lean 4.37 build + axiom audit, `silicon-emit`, `silicon-lower`, Kernel Arena NDJSON suite, C99 GCC/Clang, CUDA `sm_80` zero-float IR check, 1,000-case differential fuzzer, and multi-compiler quorum):

```powershell
.\scripts\verify_all.ps1
```

Include live AMD ROCm HIP GPU execution and lockstep SDC checking:

```powershell
.\scripts\verify_all.ps1 -RunHipGpu
```

Run individual verification components:

```powershell
# Release readiness & policy check
powershell -ExecutionPolicy Bypass -File scripts/check_release_readiness.ps1

# 4-way differential fuzzer (1,000 cases, seed 42)
python fuzz/diff_fuzz.py --seed 42 --cases 1000

# Multi-compiler quorum certification & receipt verification
python quorum/sbir_quorum.py verify-receipt receipts/*.receipt.json

# Speculative binary-bisect merge-train self-test
python scripts/merge_train.py --self-test
```

## Pull Request Checklist

- Ensure `scripts/check_release_readiness.ps1` exits `0`.
- Ensure `scripts/verify_all.ps1` passes with zero axiom-audit violations and zero differential/quorum mismatches.
- Update `CHANGELOG.md` and `docs/HARDENING_AND_VERIFICATION.md` if verification coverage or public interfaces change.
