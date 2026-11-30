# RFC: Consumer-Hardware Incremental Compilation & Proof-Irrelevance Early Cutoff for Lean 4

- **Target Repository:** `leanprover/lean4` (and Lake / build-orchestration tooling)
- **Issue Title:** `RFC: Consumer-Hardware Incremental Compilation & Proof-Irrelevance Early Cutoff for Lean 4`
- **Status:** Draft (backed by reference prototype in `lean-silicon-ir`)
- **Related RFCs:** [RFC-001](RFC-001-kernel-elab-env-split.md), [RFC-002](RFC-002-kernel-conversion-trace.md), [RFC-003](RFC-003-deterministic-binary-eval-certs.md), [RFC-004](RFC-004-industrial-compiler-pipeline.md)

## Summary

Compiling large Lean 4 developments (100k–14M+ lines, such as Mathlib or large-scale formalization monorepos) demands substantial memory and rebuild time when environments are duplicated across workers or when proof-body edits trigger downstream rebuilds. Stock Lean 4 already provides three key building blocks: `.olean` compact regions deserialized via `mmap` (`src/runtime/compact.cpp`), the `module` system (`v4.24+`, separating public `.olean` from `.olean.private`), and `Elab.async` parallel elaboration.

This RFC specifies a **seven-mechanism consumer-hardware incremental compilation architecture** that builds on those primitives with external content-addressed early cutoff and strict import auditing while adding **0 LoC to the trusted computing base (TCB)**:

1. **Proof-Irrelevance Early Cutoff (`.sbih` + `sbir-cas`):** Exploits definitional `Prop` proof irrelevance so edits confined to `theorem`/`lemma` proof bodies produce bit-identical `.sbih` interface hashes and trigger **0 downstream rebuilds** (`SKIP_EARLY_CUTOFF`), keying downstream builds on the transitive exported closure hash (`SBIR-EXPORT-v1`).
2. **Persistent Warm-Worker Pool + Shared Immutable `mmap` Arena Pages:** Complements Lean 4's `mmap`-backed `.olean` compact regions (`src/runtime/compact.cpp`) with a shared read-only `mmap` backing across persistent workers rather than cold per-process heap copies.
3. **2-Wave Header Pipelining:** Complements Lean 4's `Elab.async` by separating topological interface elaboration (Wave 1: `.sbih` + header stubs) from parallel proof-body elaboration across the repository (Wave 2).
4. **Strict Direct-Deps & Scoped `.sbprof` Import Pruning (`silicon-strict-deps`):** Audits elaborated `Expr.getUsedConstants` against declared imports to flag unused direct imports and quantify loaded environment constants (with the caveat that `Expr.getUsedConstants` cannot detect macro, notation, tactic, or `@[simp]` elaboration-only imports).
5. **Remote Distributed CAS (`sbir-cas`):** Content-addresses compiled `.olean`, `.sbir`, and `.sbih` artifacts by SHA-256 (keyed by `module_name`, `full_hash`, transitive dep `.sbih` closure, `.sbprof`, and toolchain) so consumer machines pull pre-checked upstream layers instead of rebuilding them locally.
6. **Decoupled Binary Certificate Verification (`sbir-spine` / `sbir-cli` / GPU):** Decouples heavy elaboration from binary `.sbir` v1 certificate verification (requiring `sbir-opt` / `sbir-spine` compaction on large proofs since explicit 48 B/step traces grow linearly with derivation length).
7. **Zero-TCB Soundness & Consumer Cost/Memory Model:** Keeps all orchestration, caching, and pruning strictly untrusted outside `checker/`, backed by multi-compiler quorum verification (`rust_sbir_cli`, `c99_micro_gcc`, `c99_micro_clang` on full certificates; `python_sbir_ref`, `cpp_host_ref`, `hip_gpu` as partial evaluators).

## Motivation

In conventional Lean 4 + Lake workflows, five structural bottlenecks force large formalization projects onto expensive cloud servers:

1. **Per-process `.olean` memory duplication:** Each parallel `lean` worker spawns a fresh process that deserializes and maps 3–8 GiB of upstream `.olean` environments into private memory. Running 16 parallel workers on a 32 GiB laptop immediately triggers OOM thrashing, forcing developers onto 512 GiB RAM instances.
2. **File-granularity cascading invalidation:** Lake tracks dependencies at the `.olean` file level. Editing a single tactic line inside one `theorem` proof body mutates the upstream `.olean` hash and forces full sequential recompilation of every transitive downstream module, even when no type signature, definition, or attribute changed.
3. **Serial elaboration-before-downstream:** Downstream modules cannot begin elaborating until upstream proof bodies finish, creating long critical-path chains across deep dependency DAGs.
4. **Unbounded ambient `@[simp]` / `instance` elaboration blast radius:** Transitive `import` graphs pull tens of thousands of unused declarations into `Meta.simpExtension` and `Meta.instanceExtension`, inflating elaboration time and memory per module.
5. **No remote content-addressed storage:** Without a deterministic CAS key incorporating structural interface digests, every consumer machine repeatedly re-elaborates identical Mathlib and dependency layers from scratch.

## Architecture of the 7 Consumer-Hardware Compilation Mechanisms

### Mechanism 1: Proof-Irrelevance Early Cutoff via `.sbih` + `sbir-cas`

In systems languages such as Rust (`rustc`) or C++, incremental early cutoff (as used in Bazel, Buck2, or Salsa) is fundamentally limited: inline functions, monomorphized generics, and template/macro bodies leak implementation details into downstream codegen and ABI metadata.

Lean 4's Dependent Type Theory (Calculus of Inductive Constructions) is **strictly stronger** for early cutoff because of **definitional proof irrelevance** in `Prop`:

```math
\forall (P : \mathrm{Prop}) \, (h _ 1 \, h _ 2 : P), \quad h _ 1 \equiv h _ 2.
```

Downstream typechecking and tactic elaboration depend **exclusively** on a theorem's type signature $P$, never on the proof term $t : P$.

Building on Guardrail #2 of [RFC-004](RFC-004-industrial-compiler-pipeline.md), `sbir-cas` (`tools/sbir-cas/`) and `scripts/silicon_build.py` compute two deterministic SHA-256 digests for every `.lean` module:

- **`full_hash`:** SHA-256 of normalized source bytes.
- **`sbih_hash` (Structural Interface Header):** SHA-256 of the public structural interface only—all `import`s, namespaces, `def`/`abbrev`/`inductive`/`structure`/`class`/`instance`/`axiom` declarations, `@[simp]`/`@[ext]` attributes, and **only the type signatures** of `theorem`/`lemma` declarations (stripping `:= by ...` and `:= ...` proof bodies).

**Early-Cutoff Guarantee:**
- Editing **only** a `theorem`/`lemma` proof body changes `full_hash` while keeping `sbih_hash` **bit-identical**. The modified module is re-elaborated once, its `.sbih` matches the prior digest, and all downstream modules resolve to `SKIP_EARLY_CUTOFF` (**0 downstream rebuilds**).
- Editing a `theorem` type signature, `def` body, `inductive`, `instance`, or `@[simp]` attribute changes `sbih_hash`, accurately invalidating and rebuilding only affected downstream dependents.

### Mechanism 2: Persistent Warm-Worker Pool + Shared Immutable `mmap` Arena Pages

To fit multi-million-line dependency graphs inside 16–32 GiB consumer laptops:

- **Shared Immutable Backing:** Upstream `.olean`, `.sbih`, and `.sbir` arena pages are mapped read-only (`MAP_SHARED` / Windows `CreateFileMapping` + `MapViewOfFile`) at page-aligned boundaries once per build session.
- **Persistent Warm Workers:** Instead of cold-spawning `lean` per file and duplicating 3–8 GiB of environment state $N$ times, a persistent worker pool attaches to the shared immutable `mmap` pages and maintains only per-module elaboration deltas in private heap memory.
- **Bounded Consumer Footprint:** Total host RAM scales as $M _ {\mathrm{shared}} + N \cdot M _ {\mathrm{delta}}$ rather than $N \cdot M _ {\mathrm{env}}$, keeping 8–16 parallel workers within 16–32 GiB RAM without swap thrashing.

### Mechanism 3: 2-Wave Header Pipelining

Leveraging `.sbih` contracts and the `HeaderStub` mechanism from [RFC-004](RFC-004-industrial-compiler-pipeline.md):

- **Wave 1 (Topological Interface Elaboration):** Modules are elaborated in topological order **only** for imports, definitions, inductives, structures, typeclasses, instances, attributes, and theorem type signatures (emitting `.sbih` and `sorry`-stubbed headers). Because Wave 1 skips tactic proof search, it completes in a fraction of full build time.
- **Wave 2 (100% Parallel Proof-Body Elaboration):** Once Wave 1 stabilizes `.sbih` interfaces, **every `theorem` proof body across the entire repository** is independent and elaborates 100% in parallel across all available cores (or distributed workers), with zero inter-module blocking.
- **Non-Leakage:** `PolicyGate.auditDecl` unconditionally rejects `sorryAx`, ensuring Wave 1 stubs can never cross the `.sbir` trust boundary.

### Mechanism 4: Strict Direct-Deps & Scoped `.sbprof` Import Pruning (`silicon-strict-deps`)

Implemented in [SiliconStrictDeps.lean](../../lean/SiliconStrictDeps.lean) (`lake build silicon-strict-deps`):

- Imports a target module via `Lean.importModules` (zero Mathlib dependency; `Init`/`Lean` only).
- Walks every constant defined in the target module and collects all directly referenced constants via `Expr.getUsedConstants` over both types and values, mapping each back to its defining module.
- Emits structured JSON comparing:
  - `declared_direct_imports` vs. `actually_used_direct_imports` (exact list of prunable unused imports),
  - `total_loaded_env_constants` vs. `actually_referenced_constants` (quantifying ambient elaboration blast radius),
  - `loaded_simp_or_instance_decls` (ambient `@[simp]` / `instance` search surface loaded vs. module's own constants).

Pruning unused imports and scoping `.sbprof` ambient profiles slashes tactic search time and working-set size on consumer CPUs.

### Mechanism 5: Remote Distributed CAS (`sbir-cas` Protocol)

Implemented as a standalone, `#![forbid(unsafe_code)]`, zero-external-crate Rust workspace in `tools/sbir-cas/` (depending solely on `sbir-format` for `sbir_format::sha256`):

- **Deterministic Action Key:**

```math
\mathrm{key} = \mathrm{SHA256}(\text{"SBIR-CAS-v1"} \parallel \mathrm{full\_hash} \parallel \mathrm{sorted\_dep\_sbih\_hashes} \parallel \mathrm{sbprof\_hash} \parallel \mathrm{toolchain\_id}).
```

- **Content-Addressed Layout:** Stores artifact blobs (`.olean`, `.sbir`, `.sbih`) and metadata JSON under `<store_dir>/objects/<aa>/<hex>`.
- **DAG Planner (`sbir-cas plan-build`):** Given a module dependency graph and prior store state, partitions every node into `SKIP_CACHE_HIT`, `SKIP_EARLY_CUTOFF`, or `REBUILD`.
- **Consumer Workflow:** Consumer laptops pull pre-elaborated, pre-certified Mathlib and dependency layers by SHA-256 from a remote `sbir-cas` mirror, paying local elaboration cost only for the user's active diff.

### Mechanism 6: Decoupled Binary Certificate Verification (`sbir-spine` / `sbir-cli` / GPU)

As specified in [RFC-001](RFC-001-kernel-elab-env-split.md)–[RFC-003](RFC-003-deterministic-binary-eval-certs.md), elaboration is decoupled from kernel verification:

- Once `.sbir` v1 certificates are produced (locally or fetched from `sbir-cas`), `sbir-cli`, `sbir_micro` (C99), and partial evaluators (`sbir_ref.py`, `sbir-gpu`) verify 16-byte-aligned certificate records without instantiating Lean's elaborator or holding full `.olean` environments in RAM.
- Because explicit 48 B/step traces grow linearly with derivation length (reaching multi-TB on uncompacted Mathlib/RH proofs), `sbir-opt` and `sbir-spine` compaction are required before large-scale trace verification.

### Mechanism 7: Zero-TCB Soundness & Consumer Hardware Cost/Memory Model

| Dimension | Legacy Cloud Build (`r8a.48xlarge`) | Consumer Incremental (`RFC-005`) |
| :--- | :--- | :--- |
| **Compute Hardware** | 192 vCPU / 512 GiB RAM server | 8–16 core / 16–32 GiB RAM laptop |
| **Hourly Cloud Cost** | ~\$2.45/hr–\$12+/hr (on-demand) | \$0/hr (local consumer hardware) |
| **Parallel Worker RAM** | $N \times 3\text{--}8\text{ GiB}$ duplicated `.olean` heaps | Shared `mmap` + per-worker delta |
| **Proof-Body Edit Blast Radius** | Full transitive downstream rebuild | **0 downstream rebuilds** (`SKIP_EARLY_CUTOFF`) |
| **Upstream Dependency Cost** | Full local re-elaboration | SHA-256 fetch via `sbir-cas` |
| **Added TCB LoC** | Baseline | **0 LoC** (strictly untrusted tooling) |

## Empirical Measurements (Verified on Lean 4.37 + `SiliconIR`)

All measurements below were executed directly in `lean-silicon-ir` on Lean `v4.37.0-rc1` (zero Mathlib) and `tools/sbir-cas/` (`cargo test --offline`: 13/13 PASS, 0 warnings).

### 1. Synthetic 1,000-Module DAG Early-Cutoff Benchmark (`sbir-cas bench`)

Command: `sbir-cas bench --modules 1000 --edits 50 --out-json tools/sbir-cas/bench_1000.json` (1,000 modules, 20 topological layers, 2,800 dependency edges, 50 edited modules):

| Edit Workload | Naive Rebuilds | Early-Cutoff Rebuilds | `SKIP_EARLY_CUTOFF` | `SKIP_CACHE_HIT` | Rebuild Speedup | Planner Time |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **Proof-body edits (50)** | 876 | 50 | 140 | 810 | **17.52x** (`175200` bps) | 4,766 us |
| **Signature edits (50)** | 876 | 190 | 265 | 545 | **4.61x** (`46105` bps) | 4,609 us |

### 2. Live 4-Module Lean 4.37 Early-Cutoff Demo (`scripts/silicon_build.py`)

Command: `scripts/silicon_build.py --bench-cas-demo --out-json spine_bench/cas_demo/incremental_bench_report.json` (`spine_bench/` is `.gitignore`d local output) over the 4-module dependency chain `CasBase -> CasMid -> CasTop -> CasApp` (`exit=0` across all 4 scenarios):

| Scenario | Wall Time (ms) | Rebuilt | Skipped | Outcome |
| :--- | ---: | ---: | ---: | :--- |
| **(a) Cold full build** | — | 4 | 0 | Full baseline build |
| **(b) Stock naive transitive (proof-body edit)** | — | 4 | 0 | Cascades through all 4 modules |
| **(c) Early-Cutoff CAS (same proof-body edit)** | **1,262.851** | **1** (`CasBase`) | **3** (`CasMid`/`CasTop`/`CasApp`) | **3.47x speedup** vs. naive; `.sbih` preserved; `CasApp` post-cutoff check `exit=0` |
| **(d) Type/def edit (`baseScale := 7`)** | **4,427.036** | **4** (`CasBase`, `CasMid`, `CasTop`, `CasApp`) | **0** | `.sbih` + transitive `SBIR-EXPORT-v1` closure invalidated; all 4 modules rebuilt |

### 3. Ambient Blast-Radius & Import-Pruning Audit (`silicon-strict-deps`)

Built with `lake build silicon-strict-deps` (`exit=0`, 6 jobs) and saved to `spine_bench/cas_demo/strict_deps_report.json`:

| Module | Loaded Env Constants | Referenced Constants | Blast Radius (incl. `Init`) | Loaded `@[simp]` / `instance` | Own Decls | Prunable Unused Imports |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `SiliconIR.Verify.SbirSoundness` | 70,261 | 492 | **142.81x** | 13,554 (`10,518` simp / `3,036` inst) | 60 | `[]` |
| `SiliconIR.Lower.SbirEmit` | 70,099 | 211 | **332.22x** | 13,569 | 0 | `[]` |
| `SiliconIR.Pipeline.SymGraph` | 83,963 | 245 | **342.71x** | 14,766 | 16 | `["Lean.Data.Json"]` |
| `SiliconIR.EvalVM.Soundness` | 70,305 | 222 | **316.69x** | 13,598 | 29 | `[]` |

Because every Lean module implicitly loads the `Init` prelude (~70k constants), `Expr.getUsedConstants` reports **142x–343x** loaded-vs-referenced ratios even on `Init`-only modules. Furthermore, `Expr.getUsedConstants` only sees kernel-level term references and cannot detect elaboration-only imports (macros, notations, tactics, or `@[simp]` attributes), so flagged unused imports such as `Lean.Data.Json` in `SiliconIR.Pipeline.SymGraph` are advisory and require compiler verification before removal.

## Security and 0-TCB Proof

Every component introduced by this RFC is **strictly untrusted** and adds **0 LoC** to the `checker/` TCB workspace:

- **`tools/sbir-cas/`:** Standalone Rust crate with `#![forbid(unsafe_code)]`, zero floating-point (`f32`/`f64`), and zero external crates beyond `sbir-format` (`sha256`). A bug in `.sbih` extraction or CAS lookup can at worst trigger a cache miss or stale skip that is immediately caught by kernel verification.
- **`lean/SiliconStrictDeps.lean` & `scripts/silicon_build.py`:** Pure read-only analysis and build orchestration over stock `lake env lean`. Neither emits nor signs trust verdicts.
- **End-to-End Trust Boundary:** Every artifact pulled from `sbir-cas` or produced by Wave 2 elaboration must pass `PolicyGate` (`sorryAx` rejection) and independent verification by the full TCB checkers (`rust_sbir_cli`, `c99_micro_gcc`, `c99_micro_clang`), with partial evaluation support from `python_sbir_ref`, `cpp_host_ref`, and `hip_gpu` on the `E_EVAL`/`C_EVAL`/`C_REFL`/`W_NAT_OP` subset.

## Compatibility

- **Zero changes to Lean 4 core type theory or `.olean` format:** All mechanisms operate over stock Lean 4 (`v4.37.0-rc1` tested) and standard `Lean.Environment` APIs.
- **Backward-compatible `.sbir` v1 wire format:** `sbir-cas` stores standard `.sbir` v1 certificates and `.sbih` JSON headers with zero wire-format changes.
- **Cross-platform:** `tools/sbir-cas/` and `scripts/silicon_build.py` (pure Python 3 stdlib) run on Windows and Linux without external dependencies.

## Alternatives Considered

1. **File-hash-only caching in Lake / Bazel without `.sbih`:** Fails to exploit `Prop` proof irrelevance; any whitespace or tactic edit inside a `theorem` proof body cascades through the entire downstream DAG.
2. **Embedding CAS or `mmap` orchestration inside `sbir-core`:** Would bloat the frozen micro-TCB and couple build caching to soundness verification. Keeping all 7 mechanisms outside `checker/` preserves 0 added TCB LoC.
3. **Regex-based import pruning instead of `Expr.getUsedConstants`:** Misses implicit typeclass instances, coercion chains, and notation elaborators that only appear in the elaborated `Lean.Environment`.

## `leanprover/lean4` RFC Evaluation Criteria

1. **User Experience:** Instantaneous local edit-compile cycles on 16–32 GiB laptops via proof-irrelevance early cutoff, pruned imports, and remote CAS hits.
2. **Beneficiaries:** Individual formalizers, Mathlib contributors, CI pipelines, and multi-agent formalization swarms operating without datacenter servers.
3. **Community Feedback Plan:** Publish `sbir-cas` benchmarks, `silicon-strict-deps` blast-radius reports, and the 4-module Lean 4.37 Early-Cutoff demo on Lean Zulip (`#lean4-dev` and `#lake`) alongside `RFC-001`–`RFC-004`.
4. **Maintainability:** All seven mechanisms are modular, opt-in, and completely decoupled from Lean's C++ kernel and external checker TCBs.
