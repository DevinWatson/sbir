# Pure-Silicon Proof-Spine Collapser (`sbir-spine`)

`sbir-spine` is a clean-room, zero-TCB proof-spine collapser and minimal Lean 4.37 back-emitter (`tools/sbir-spine/`) paired with pure-integer GPU Pareto inlining and structural clone-mining kernels (`checker/sbir-gpu/`). It collapses bloated LLM-generated Lean 4 proofs ("AI slop") into minimal, deterministic, stock-Lean-4.37-compiling proof spines while adding **0 LoC to the Trusted Computing Base (TCB)**.

## Architecture: 6-Pass Pure-Silicon Spine Collapse (0 LoC Added to TCB)

`tools/sbir-spine/` lives outside `checker/`, depends only on `sbir-format` (zero external Cargo crates, offline-buildable, zero floating-point operations in core collapse logic), and ingests both `lean4export` v3.1+ NDJSON (emitted by `silicon-export`) and Core `.sbir` v1 binaries.

1. **Pass 1 — Exact Root-Cone Tree-Shake:** Starting from `--roots` (or all top-level declarations if omitted), computes exact transitive reachability over declaration references and drops all unreachable declarations, expressions, and universe levels.
2. **Pass 2 — Alpha + Hypothesis-Permutation + Dead-Level-Param Canonical Dedup:** Strips unused universe level parameters from non-root theorems, canonicalizes theorem types modulo binder names, `BinderInfo`, and independent `forallE` hypothesis permutations, and merges equivalent theorems (by `Prop` proof irrelevance) onto the smallest proof term.
3. **Pass 3 — Sound Kernel Term Normalization (No `--eta`):** Strips `mdata`, zeta-reduces closed `letE`, beta-reduces `(fun x => body) arg`, eliminates `id _ x -> x`, and collapses `Eq.symm (Eq.symm p) -> p`, `Eq.trans (Eq.refl _) p -> p`, `Eq.trans p (Eq.refl _) -> p`, `Eq.mpr (Eq.refl _) p -> p`, and `Eq.mp (Eq.refl _) p -> p`. Unsound eta-contraction is strictly excluded.
4. **Pass 4 — Fixed-Point DAG Inlining:** Iteratively inlines single-use (`uses == 1`) non-root theorems and bounded small multi-use glue theorems (or an explicit `--schedule-json` from the GPU Pareto optimizer) until fixed point, followed by root-cone tree-shaking and Pass 3 cleanup.
5. **Pass 5 — Bottom-Up Subtree Clone Mining & Optimal `let`-CSE + Global Hash-Consing:** Computes 64-bit pure-integer bottom-up structural hashes across surviving proof terms, factors repeated subterms (`depth >= 2`, `uses >= 2`, `size >= 4`) into `let` bindings only when `cost(let-shared) < cost(inlined)`, and re-hash-conses the `Expr` and `Level` arenas.
6. **Pass 6 — Back-Emission (`sbir-to-lean`), Mode B Refactor Plan & `.sbir` v1 Export:**
   - `--out-lean`: Emits a self-contained, deterministic Lean 4.37 file in topological order with `set_option autoImplicit false`, skipping standard `Init`/`Prelude` built-ins (`Eq`, `And`, `Or`, `id`, etc.) and avoiding tactic search (`simp`, `grind`, `with_unfolding_all`).
   - `--out-plan`: Emits a structured JSON refactoring plan listing dead declarations, semantic/hypothesis-permuted duplicates, single-use inline candidates, and clone hotspots.
   - `--out-sbir`: Emits a Core `.sbir` v1 binary verifiable by `sbir-cli`, `sbir_ref.py`, `sbir_micro_gcc`, and `sbir_host_ref`.

### GPU Acceleration (`checker/sbir-gpu/`)

Two single-source pure-integer C++17 kernels (`sbir_spine_abi.h`, `sbir_spine_gpu.hip`, `sbir_spine_cuda.cu`) accelerate large-scale schedule search and cross-declaration clone discovery:

- **`sbir_pareto_inline_kernel`:** Evaluates multi-trajectory bitmask inlining schedules across hot multi-use declarations to maximize net `Expr`/byte reduction including cascade elimination of single-use callees.
- **`sbir_clone_mine_kernel`:** Computes bottom-up depth `3..8` 64-bit structural hashes (`splitmix64` + bijective integer mix, zero floats, zero divisions) and aggregates cross-declaration clone groups in an open-addressed atomic hash table.
- **Portability & Determinism:** Compiled for AMD ROCm `gfx1100` (`.hsaco`) and NVIDIA CUDA `sm_80` LLVM IR (`sbir_spine_sm80.ll` verified at `0` floating-point instructions), with 100% deterministic CPU replay.

---

## Verified End-to-End Benchmark Results

All benchmarks below are reproducible via `python bench/run_spine_e2e.py` (results recorded in `spine_bench/e2e_results.json`) and `.\bench\run_spine_gpu.ps1` (results recorded in `bench/spine_gpu_results.json`).

### Benchmark A — `AiSlopDemo.lean` -> Minimal Stock Lean 4.37 Spine

Input: `lean/SiliconIR/Examples/AiSlopDemo.lean` exported via `silicon-export` (`--all-in-prefix SiliconIR.Examples.AiSlop`, `4,540` NDJSON lines, `250,955` bytes, `363` decls / `3,463` `Expr` nodes) with root `SiliconIR.Examples.AiSlop.headline_theorem`.

| Metric | Before (`AiSlopDemo.lean`) | After (`AiSlopCollapsed.lean`) | Reduction |
|---|---:|---:|---:|
| Lean source lines | 1,659 | 9 | 99.46% |
| Lean source bytes | 60,780 | 484 | 99.20% |
| Declarations | 323 (363 in NDJSON) | 1 | 99.69% |
| `Expr` arena nodes | 3,463 | 26 (`38` proof nodes) | 99.25% |
| `sbir-spine` wall time | — | 34.74 ms | — |
| Stock `lake env lean` check | 3,845.37 ms | 1,179.70 ms | 3.26x faster |

**Collapse breakdown (`ai_slop_report.json`):** Pass 1 pruned `238` dead decls; Pass 2 merged `110` duplicate/hypothesis-permuted theorems; Pass 3 applied `15` term normalizations; Pass 4 inlined `3` single-use spine steps.

**Stock Lean 4.37 Verification:**
- `lake env lean spine_bench/AiSlopCollapsed.lean`: **exit 0**.
- Axiom audit (`#print axioms SiliconIR.Examples.AiSlop.headline_theorem`): `'SiliconIR.Examples.AiSlop.headline_theorem' does not depend on any axioms` (0 `sorryAx`, 0 `ofReduceBool`, 0 `native_decide`).
- Definitional type-identity audit (`_sbirSameType`): **exit 0** against `SiliconIR.Examples.AiSlopDemo`.

### Benchmark B — 150 Real Lean 4.37 `Init` `.sbir` Certificates (`init_corpus_out/`)

| Metric | Value |
|---|---:|
| Certificates processed | 150 |
| Total size before | 3,770,320 B (`3.60` MiB) |
| Total size after (`spine_bench/init_collapsed/`) | 1,422,432 B (`1.36` MiB) |
| Aggregate byte savings | 2,347,888 B (**62.27%**) |
| Total collapse wall time | 4,478.09 ms (**33.50 certs/s**) |
| `sbir-cli.exe verify` | **150 / 150 `ACCEPT (0)`** |
| `sbir_micro_gcc.exe` (ISO C99) | **150 / 150 `ACCEPT (0)`** |

### Benchmark C — 10,000+ Line Synthetic AI-Slop NDJSON Stress Test

Generated `spine_bench/slop_10k.ndjson` (`16,445` lines, `953,447` bytes, `2,000` decls, `2,426` `Expr` nodes) containing `1,200` dead lemmas with `id` chains, `400` cross-name/hypothesis-permuted duplicates, and a `400`-step single-use glue chain ending at `Slop10k.slop_10k_root`.

| Metric | Before (`slop_10k.ndjson`) | After (`Slop10kCollapsed.lean`) |
|---|---:|---:|
| Lines | 16,445 | 6 |
| Bytes | 953,447 | 180 |
| Declarations | 2,000 (`2,001` in graph) | 1 |
| `Expr` arena nodes | 2,426 | 7 (`5` proof nodes) |
| `sbir-spine` wall time | — | 57.65 ms |
| Stock `lake env lean` check | — | 925.07 ms |
| `#print axioms` | — | 0 axioms (`exit 0`) |

### RX 7900 XTX GPU Spine Optimizer (`bench/spine_gpu_results.json`)

| Metric | Measured Value |
|---|---:|
| Device / Backend | AMD Radeon RX 7900 XTX (`gfx1100`, `AMD_HIP`) |
| Pareto Inline Search | `256` decls, `65,536` trajs x `64` steps = `4,194,304` evals in `307.878 ms` (`13.62M` evals/s) |
| Best Pareto schedule (`traj=51303, step=61`) | `net_expr_save = 1,569`, `net_byte_save = 25,104`, `inlined = 48`, `cascades = 44` |
| Bottom-Up Clone Miner (depth `3..8`) | `262,144` `SpineExpr` nodes in `49.812 ms` (`5.26M` nodes/s) |
| Clone mining yield | `88,464` eligible nodes, `84,384` unique subtrees, `16` cross-decl groups (`4,096` instances) |
| Total GPU time vs. CPU replay | `357.690 ms` GPU vs. `504.768 ms` CPU replay |
| `cpu_gpu_mismatches` | **0** |
| CUDA `sm_80` float ops (`sbir_spine_sm80.ll`) | **0** |

---

## Honest Analysis: DAG Minimality vs. Surface Lean 4 Text

1. **Kernel DAG minimality is exact within the implemented rules:** Inside `SpineGraph`, hash-consing, root-cone tree-shaking, canonical hypothesis-permutation dedup, and fixed-point single-use inlining produce a canonical, cycle-free proof DAG without dead lemmas or redundant `id`/`Eq.refl`/`Eq.symm` wrappers.
2. **Surface Lean 4 text is intentionally explicit, not human-idiomatic:** `sbir-to-lean` emits explicit lambda binders, `let _s0 := ...` bindings, and universe/type annotations rather than tactic scripts (`simp`, `ring`, `aesop`). This makes re-elaboration deterministic and fast (`~1s` per file) with zero tactic search, at the cost of verbose explicit binders when proofs are large.
3. **Scope of `.sbir` v1 export vs. `.lean` export:** `sbir-spine` always emits `--out-lean`, `--out-plan`, and `--report` for any `lean4export` v3.1+ NDJSON input; `--out-sbir` targets the Core `.sbir` v1 subset (used directly in Benchmark B across all `150` `Init` certificates).
4. **Pareto & clone heuristics are untrusted hints:** The GPU Pareto and clone-mining kernels (`sbir_spine_gpu.hip`) guide *which* multi-use lemmas to inline or factor, never *whether* a proof is valid. Every collapsed output is still checked independently by stock Lean 4.37 (`lake env lean`) or the frozen `.sbir` TCB (`sbir-cli`, `sbir_micro_gcc`, `sbir_ref.py`).

## Integration with Phase 7 (`.sbih` / `.sbprof` + `merge_train.py`)

For million-line AI-slop repositories, `sbir-spine` slots directly into the Phase 7 industrial compiler pipeline (`RFC-004`) as an untrusted post-elaboration / pre-merge compaction stage:

- **Contract preservation (`Gate 0`):** Root declarations passed via `--roots` preserve their exact definitional types and `.sbih` binary signature digests (`sbir-opt iface-diff`), while `.sbprof` tracks ambient `@[simp]`/`instance` contracts so collapsing internal proof spines never breaks downstream callers.
- **Speculative Merge Train (`scripts/merge_train.py`):** LLM-authored PR shards can run `silicon-export` -> `sbir-spine collapse --out-lean --out-plan` -> `lake env lean` inside `Gate 1` binary-bisection batches before `Gate 2` multi-compiler quorum certification (`sbir_quorum.py`), ejecting any bloated or broken shard while landing only minimal, axiom-clean proof spines.
