# RFC: Opt-In Kernel Conversion-Trace Emission for Zero-Search External Certificates

- **Target Repository:** `leanprover/lean4`
- **Issue Title:** `RFC: Opt-In Kernel Conversion-Trace Emission for Zero-Search External Certificates`
- **Status:** Draft (backed by reference prototype in `lean-silicon-ir`)

## Motivation

Every external Lean 4 checker today (`Lean4Lean`, `nanoda`, `kefir`, etc.) must re-implement Lean's C++ `type_checker.cpp` definitional-equality search heuristics (`WHNF`, lazy delta unfolding order, eta expansion, proof-irrelevance discovery, universe-level normalization). This has two drawbacks:

1. **Duplicated heuristic search in every TCB:** Re-implementing conversion search in every independent checker increases TCB size and risks subtle divergence on edge cases (such as indexed recursor reduction, `Prop`-structure projections, and universe `imax` normalization).
2. **Barrier to lockstep/parallel verification:** Search-based typechecking is inherently sequential per declaration, whereas replaying an explicit, flat, dependency-leveled conversion/typing derivation is embarrassingly parallel across both CPU cores and GPU wavefronts (HIP/CUDA).

## Proposal

Add a strictly **opt-in, zero-overhead-when-disabled** trace hook (`--emit-kernel-trace` or `Kernel.TraceSink`) inside `src/kernel/type_checker.cpp` that emits a flat stream of primitive typing, reduction (`beta`, `zeta`, `delta`, `iota` with explicit index witness, `proj` with explicit `Prop`-field guard, `quot`, `nat_lit`), and conversion steps whenever the kernel checks a declaration.

Crucially, the trace emitter is **untrusted**: any external checker independently verifies every emitted step without trusting Lean's elaborator or search heuristics.

### Reference Demonstration

In `lean-silicon-ir`, flat dependency-leveled `.sbir` v1 certificates (48 B fixed-width steps, zero-copy aligned arenas) are verified across multiple implementations:
- **Full SBIR v1 checkers:** `#![no_std]` `#![forbid(unsafe_code)]` Rust (`sbir-format` + `sbir-core` + `sbir-inductive`, `7,848` raw LoC / `7,161` code LoC) and strict ISO C99 (`checker/sbir-c99/`, GCC & Clang).
- **Partial evaluators (`E_EVAL`/`C_EVAL`/`C_REFL`/`W_NAT_OP`, returning `INCONCLUSIVE` on typing steps):** Clean-room Python reference (`ref-checker/sbir_ref.py`), Portable Host C++ (`sbir_host_ref`), and Single-source GPU kernel (`sbir_gpu_core.h`) targeting AMD ROCm HIP and NVIDIA CUDA.

### Explicit SBIR v2 Roadmap (Missing Lean 4 / Mathlib Rules)

`SBIR v1` is a prototype trace format covering core CIC rules and exact arithmetic (`E_EVAL`). Supporting full Lean 4 / Mathlib exports requires adding the following explicit **SBIR v2 roadmap items**:
- Function $\eta$ and structure $\eta$ definitional equality rules
- `Nat` literal $\leftrightarrow$ `Nat.zero`/`Nat.succ` bridge and `String` literals
- Local `let` unfolding (`W_DELTA_LOCAL`)
- `Const` universe-level congruence
- `Prop`-structure `Proj` reduction
- Mutual and nested inductive declarations (beyond single-type strict positivity)

## `leanprover/lean4` RFC Evaluation Criteria

1. **User Experience:** Zero runtime cost when disabled; enables instant offline verification and exact failing-step diagnostics mapped back to Lean source spans via sidecar views.
2. **Beneficiaries:** High-assurance verification users, Lean Kernel Arena checkers, hardware-accelerated certificate verifiers, and AI proof pipelines needing fast, granular step-level feedback.
3. **Community Feedback Plan:** Share trace schema and Lean Kernel Arena benchmarks on Lean Zulip (`#lean4-dev`) to align trace granularity with `lean4export` v3.1+ NDJSON maintainers.
4. **Maintainability:** Read-only instrumentation at existing `type_checker.cpp` decision points behind a compile-time/runtime flag; does not alter kernel reduction semantics.
