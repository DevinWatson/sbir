# RFC: Deterministic Exact Binary/Dyadic Evaluation Certificates as a Sound Alternative to `native_decide`

- **Target Repository:** `leanprover/lean4`
- **Issue Title:** `RFC: Deterministic Exact Binary/Dyadic Evaluation Certificates as a Sound Alternative to native_decide`
- **Status:** Draft (backed by reference prototype in `lean-silicon-ir`)

## Motivation

Heavy finite computational proofs in Lean 4—such as wide `BitVec` / carry-less (`clmul`) identities, large integer modular checks, and exact dyadic/interval enclosures—currently face an uncomfortable choice:

1. **Kernel reduction (`decide` / `rfl`):** Sound, but orders of magnitude slower on wide bit-vectors, `Int`, and nested arithmetic (no kernel acceleration for `BitVec`, `Int`, `Nat.log2`, or dyadic arithmetic).
2. **Compiled evaluation (`native_decide`):** Fast, but introduces a compiler-in-TCB axiom (historically `Lean.ofReduceBool`, and in Lean `v4.37.0-rc1` per-theorem `_native.native_decide.ax_*` axioms). This puts the entire Lean compiler, C backend, and runtime into the TCB and breaks independent external checkers (`Lean4Lean`, `nanoda`, `lean-kernel-arena`).

## Proposal

Complement Lean's kernel with a **small, declarative, deterministic exact-binary evaluation interface** (`ExactEval`) that:

1. **Separates untrusted search from exact certification:** Floating-point code (`Float`), GPU heuristics, or SMT solvers may run freely during elaboration/tactics to produce candidate witnesses, but **floats can never cross into the certificate or evaluator**.
2. **Supports exact finite binary primitives natively:**
   - Canonical limbed `Nat` / `Int` with explicit limb caps (`OVERFLOW` → `INCONCLUSIVE`, never `ACCEPT`)
   - Canonical fixed-width `BitString` (`BitVec`) including bitwise, modular, and carry-less (`CLMUL`) operations
   - Exact `DyadicBall` (`m * 2^e ± err * 2^err_e`) with outwardly-rounded interval arithmetic and exact endpoint comparisons
3. **Backs every opcode with a Lean-proved reflection theorem:** No opaque compiler axiom; deterministic step budgets ensure bit-identical verdicts on CPU, AMD HIP, and NVIDIA CUDA.

### Reference Demonstration

In `lean-silicon-ir` (tested on Lean `v4.37.0-rc1`):
- [DyadicBall.lean](../../lean/SiliconIR/Primitives/DyadicBall.lean) & [Soundness.lean](../../lean/SiliconIR/EvalVM/Soundness.lean) prove AST-level `DyExpr.evalBall` soundness (`CertGoal.check_sound` + `vmEnvOk_nonempty` non-vacuity witness) using **only `[propext, Classical.choice, Quot.sound]`** — zero `sorry`, zero `_native.native_decide.ax_*` *(scope note: `EvalVM/Soundness.lean` verifies the AST `DyExpr.evalBall` evaluator, not the full `evalVM` bytecode loop or `DyExpr.compile` yet)*.
- [SiliconEmit.lean](../../lean/SiliconEmit.lean) runs untrusted `Float.sqrt 2.0` above the boundary, quantizes to an exact `DyadicBall`, discards the `Float`, and emits `.sbir` certificates (`E_EVAL` certifies `rhs ≡ rhs` per Errata 2, with proposition meaning carried by Lean's `CertGoal.check_sound`) verified on the `E_EVAL`/`C_EVAL`/`C_REFL` subset by Rust, Python, Host C++, and AMD RX 7900 XTX HIP (with portable NVIDIA CUDA support).
- [PolicyGate.lean](../../lean/SiliconIR/Lower/PolicyGate.lean) explicitly detects and refuses Lean 4.37's `_native.native_decide.ax_*` axioms at the boundary.

## `leanprover/lean4` RFC Evaluation Criteria

1. **User Experience:** Allows users to keep `decide`-level soundness while running heavy bit-vector and numerical-enclosure proofs via untrusted float/GPU witness search + tiny exact reflection/certificate checking.
2. **Beneficiaries:** Formalized numerical analysis, cryptography/ZK verification (`BitVec` / `CLMUL`), verified linear algebra / positivity certificates, and external kernel maintainers.
3. **Community Feedback Plan:** Present the prototype (`SiliconIR` Lake package + `sbir-cli` Arena checker) on Lean Zulip (`#lean4`, `#lean4-dev`) and solicit feedback from `bv_decide` and `Lean4Lean` maintainers.
4. **Maintainability:** Purely additive small opcode table (`~30` pure-integer SSA opcodes) with formal Lean semantics and differential fuzzing; requires zero changes to Lean's core type theory.

## Empirical Batch Benchmark (AMD RX 7900 XTX, 10,000 Distinct Certificates)

To measure real-world throughput of full cryptographic + VM certificate verification (11-section SHA-256 + 12-leaf Merkle root + `E_EVAL` SSA VM execution) on GPU vs. CPU, we ran [run_gpu_bench.ps1](../../bench/run_gpu_bench.ps1) on **10,000 distinct SBIR v1 certificates** (`11,272,000` payload bytes in `bench/batch_10k.sbirpack`, generated locally by [gen_batch_certs.py](../../bench/gen_batch_certs.py)):

- **Workload mix (10,000 distinct certs):** 40% `DyadicBall` enclosures (`DY_ADD` + `DY_SQR` + `DY_STRICT_POS`), 35% `BitVec256` carry-less multiplication (`BV_CLMUL` + `BV_EQ`), 10% 64-bit `BigInt` (`INT_ADD` / `INT_MUL`), 5% VM value mismatch (`REJECT`), 5% `C_SYM` stratum violation (`sbir-cli.exe`/`sbir_micro_gcc.exe` return `REJECT`; `sbir_gpu_core.h` conservatively returns `INCONCLUSIVE` for CPU fallback), and 5% step-budget exhaustion (`INCONCLUSIVE`).
- **Multi-checker parity:** 100 spot-checked `.sbir` files passed `sbir-cli.exe` (Rust) and `sbir_micro_gcc.exe` (ISO C99) with `0` mismatches.
- **Portable integer-only IR:** [sbir_hip_batch_kernel.hip](../../checker/sbir-gpu/kernels/sbir_hip_batch_kernel.hip) compiled to both `gfx1100` (`.hsaco`) and NVIDIA `sm_80` LLVM IR (`.ll`) with **`0` floating-point instructions**.

| Metric | Measured Value ([results_rx7900xtx.json](../../bench/results_rx7900xtx.json)) |
| :--- | :--- |
| Device | `AMD Radeon RX 7900 XTX` (`gfx1100`, ROCm 6.4) |
| Certificates verified (`num_certs`) | `10,000` (`11,272,000` bytes) |
| Verdicts (`ACCEPT` / `REJECT` / `INCONCLUSIVE`) | `8,500` / `500` / `1,000` |
| Host-to-Device transfer (`h2d_ms`) | `19.878 ms` |
| Kernel execution (`kernel_ms`) | `39.450 ms` |
| Device-to-Host transfer (`d2h_ms`) | `4.285 ms` |
| **GPU End-to-End (`h2d + kernel + d2h`)** | **`63.613 ms`** (**`157,200.3 certs/s`**) |
| Single-threaded CPU replay (`sbir_gpu_core.h`) | `147.125 ms` (`67,969.5 certs/s`) |
| **End-to-End Speedup (GPU vs. 1T CPU)** | **`2.31x`** |
| **CPU-vs-GPU Mismatches (`cpu_gpu_mismatches`)** | **`0`** |

> **Consumer Non-ECC GPU SDC Caveat:** Consumer GPUs (including the RX 7900 XTX) lack hardware ECC on VRAM/compute units and are susceptible to silent data corruption (SDC) under load. Consequently, GPU execution is treated as an untrusted high-throughput filter/screener: [sbir_hip_batch_bench.cpp](../../checker/sbir-gpu/src/sbir_hip_batch_bench.cpp) runs a full deterministic CPU replay over all `10,000` certificates and asserts `cpu_gpu_mismatches == 0` before accepting any batch result. End-to-end GPU latency (`63.613 ms`, including PCIe H2D/D2H) is reported honestly alongside kernel-only time (`39.450 ms`).
