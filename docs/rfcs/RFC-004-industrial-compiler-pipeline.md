# RFC: Industrial Compiler Pipeline for Parallel Formalization (`SymGraph`, Frozen Contracts, Header Stubs, Speculative Merge Trains, and Untrusted LTO)

- **Target Repository:** `leanprover/lean4` (and Lake / build-orchestration tooling)
- **Issue Title:** `RFC: Industrial Compiler Pipeline for Parallel Formalization and Zero-TCB Artifact Compaction`
- **Status:** Draft (backed by reference prototype in `lean-silicon-ir`)

## Summary

Large-scale formalization efforts—whether human-authored monorepos (Mathlib) or multi-agent parallel synthesis pipelines—routinely hit bottlenecks at module boundaries: implicit `variable (...)` capture drift, silent `@[simp]` / `instance` search-state breakage, sequential module-by-module elaboration queues, serialized merge conflicts, and bloated intermediate proof artifacts.

This RFC specifies a **five-guardrail industrial compiler pipeline** that treats parallel formalization like a modern distributed compiler infrastructure while adding **0 LoC to the trusted computing base (TCB)**:

1. **Guardrail #1 (`SymGraph`):** Deterministic, elaborated typed symbol-graph extraction (`name`, `kind`, `levelParams`, explicit `binders` telescope, and `usedConstants`).
2. **Guardrail #2 (`.sbih` + `.sbprof` Frozen Interface Contracts):** Dual-layer millisecond contract diffing covering both kernel signatures (`.sbih` alpha-invariant SHA-256 `Expr` DAGs) and ambient elaboration search state (`.sbprof` exported `@[simp]` lemmas, typeclass `instance`s, and public signature digests).
3. **Guardrail #3 (Header-Stub Pipelining):** Parallel wave compilation via header-only `.lean` stubs (`sorry` bodies) whose non-leakage across the trust boundary is mechanically enforced by `PolicyGate` refusing `sorryAx`.
4. **Guardrail #4 (Speculative Binary-Bisect Merge Train):** Three-gate merge train (`Gate 0` millisecond contract check $\to$ `Gate 1` recursive $N \to N/2 \to \dots \to 1$ binary-bisect integration $\to$ `Gate 2` multi-compiler cryptographic quorum commit).
5. **Guardrail #5 (Untrusted Typed IR LTO Compaction — `sbir-opt`):** Standalone, zero-TCB binary DAG optimizer performing reachability dead-code elimination (DCE), whole-program hash-consing/deduplication, and trivial `C_REFL` compaction on `.sbir` v1 certificates.

## Motivation

In conventional Lean 4 workflows, scaling beyond a single developer or sequential CI runner exposes five failure modes:

1. **Unindexed implicit context:** Section-level `variable (...)` binders and universe parameters are invisible in naive text diffs, causing downstream shards to fail late with opaque binder-mismatch errors.
2. **Ambient proof-search fragility:** Deleting or altering a single `@[simp]` lemma or `instance` in an upstream shard silently breaks dozens of downstream tactic scripts even when the kernel theorem signature is unchanged.
3. **Sequential elaboration bottlenecks:** Downstream modules must wait for full proof-body elaboration of upstream modules, even though downstream elaboration only needs upstream theorem statements and attributes.
4. **All-or-nothing merge queues:** A single broken shard stalls an entire parallel batch, forcing manual bisection or full sequential re-runs.
5. **Redundant binary proof bloat:** Uncompacted proof traces carry dead helper nodes, duplicate universe levels/limbs, and redundant reflexivity chains across disk, network, and GPU verification buffers.

## Architecture of the 5 Industrial Compiler Guardrails

### Guardrail #1: Typed AST / Environment Symbol Graph (`SymGraph`)

Implemented in [SymGraph.lean](../../lean/SiliconIR/Pipeline/SymGraph.lean) (`silicon-pipeline symgraph`):

- Queries the live elaborated `Lean.Environment` rather than brittle regex/CST heuristics.
- For every declaration in a target namespace, records:
  - `name` and `kind` (`thm`, `def`, `induct`, `ctor`, `rec`, `axiom`, `opaque`)
  - Exact ordered `levelParams`
  - Exact elaborated `binders` telescope (`BinderInfo` + type representation), capturing all implicit `variable (...)` arguments deterministically
  - Sorted, deduplicated `usedConstants` via `Expr.getUsedConstants` *(caveat: `Expr.getUsedConstants` captures kernel term references only and cannot detect macro, notation, tactic, or `@[simp]` elaboration-only imports)*
- Emits deterministic JSON for downstream dependency scheduling, impact analysis, and shard partitioning.

### Guardrail #2: Frozen Interface Contracts (`.sbih` + `.sbprof`)

Interface stability is split into two orthogonal, millisecond-checkable contracts:

1. **Kernel Binary Interface Header (`.sbih`):**
   - Extracted by `sbir-opt iface <in.sbir> <out.sbih.json>` and checked by `sbir-opt iface-diff <old.sbih.json> <new.sbih.json>`.
   - Records each exported `DEPS` entry's `kind`, `flags`, `num_lparams`, canonical structural SHA-256 hash of its `Expr` type DAG (alpha-invariant and independent of `.sbview` names or `STEPS` proof bodies), and `decl_digest`.
   - `iface-diff` exits `0` when all prior exports preserve identical structural signatures (even across binder renamings such as `propIdA` vs. `propIdB`), and exits `1` with a structured JSON diff on any removed or altered signature.
2. **Ambient Elaboration Profile (`.sbprof`):**
   - Extracted by `silicon-pipeline freeze-prof <out.sbprof.json>` and checked by `silicon-pipeline diff-prof <old.sbprof.json> <new.sbprof.json>` ([ElabProfile.lean](../../lean/SiliconIR/Pipeline/ElabProfile.lean)).
   - Captures all exported `@[simp]` lemmas (`Meta.simpExtension`), all global typeclass `instance`s (`Meta.instanceExtension`), and canonical signature digests.
   - `diff-prof` catches deleted `@[simp]` lemmas, removed `instance`s, or changed public signatures in milliseconds before expensive downstream builds start.

### Guardrail #3: Pipelined Header-Stub Compilation

Implemented in [HeaderStub.lean](../../lean/SiliconIR/Pipeline/HeaderStub.lean) (`silicon-pipeline emit-stubs <out_dir>`):

- Emits header-only `.lean` stubs containing exact theorem/definition signatures, `-- HEADER_STUB_DO_NOT_CERTIFY` banners, and `sorry` proof bodies.
- Downstream shards can elaborate and typecheck against upstream stubs in parallel waves without waiting for upstream proof bodies to finish.
- **Mechanical Non-Leakage:** `PolicyGate.auditDecl` unconditionally rejects any declaration whose transitive axiom footprint includes `sorryAx`. Thus, header stubs can accelerate parallel elaboration while remaining **physically incapable** of crossing the `.sbir` trust boundary.

### Guardrail #4: Speculative Binary-Bisect Merge Train

Implemented in [merge_train.py](../../scripts/merge_train.py) (pure Python 3 stdlib):

Executes a three-gate speculative pipeline over an ordered shard queue:

- **Gate 0 (Millisecond Contract Check):** Runs `sbir-opt iface-diff` (`.sbih`) and `silicon-pipeline diff-prof` (`.sbprof`) per shard. Contract-breaking shards (e.g., deleted `@[simp]` lemmas or altered signatures) are ejected immediately before any batch build runs.
- **Gate 1 (Binary Reduction Tree $N \to N/2 \to \dots \to 1$):** Speculatively validates all Gate-0 survivors as a single batch. If the batch passes, all shards merge in one step. If it fails, the train recursively bisects left/right halves down to singletons, ejecting **only** the failing shard(s) while merging all green shards.
- **Gate 2 (Quorum Commit Gate):** Invokes `quorum/sbir_quorum.py` on merged `.sbir` outputs to require multi-compiler agreement (`rust_sbir_cli` and `c99_micro_gcc`/`c99_micro_clang` counted as 1 `c99_micro` family on full typing/conversion steps; `python_sbir_ref`, `cpp_host_ref`, and optional `hip_gpu` as partial evaluators on `E_EVAL`/`C_EVAL`/`C_REFL`/`W_NAT_OP`, rejecting unanimous `INCONCLUSIVE`) before advancing trunk.

### Guardrail #5: Untrusted Typed IR LTO Compaction (`sbir-opt`)

Implemented as a standalone crate (`tools/sbir-opt/`) outside the `checker/` TCB workspace:

- **`sbir-opt optimize <in.sbir> <out.sbir>`** parses an `.sbir` v1 binary via `sbir-format::SbirView` and runs three untrusted compaction passes:
  1. **Reachability Dead-Code Elimination (DCE):** Computes the transitive closure from terminal `STEPS` and referenced `DEPS`, dropping unreachable `STEPS`, `CONTEXTS`, `NODES`, `LEVELS`, `LISTS`, `LIMBS`, `BITSTRINGS`, `DYADICS`, `DEPS`, `ENGINE_TABLE`, and `VM_CODE` rows.
  2. **Whole-Program Hash-Consing & DAG Deduplication:** Canonicalizes and deduplicates identical `LEVELS`, `NODES`, `LIMBS`, `BITSTRINGS`, `DYADICS`, and `CONTEXTS`, remapping all arena indices deterministically.
  3. **Conversion-Chain Compaction:** Collapses redundant identity `C_REFL` steps while preserving step-index monotonicity and DAG validity.
- Re-emits a canonical 16-byte-aligned `.sbir` v1 file with recomputed 12-leaf SHA-256 Merkle root.

## Security and 0-TCB Proof

Every component in this pipeline is **strictly untrusted**:

- `tools/sbir-opt/` lives outside `checker/` and depends only on `sbir-format` for wire parsing/serialization; **0 LoC** is added to `sbir-core`, `sbir-inductive`, `sbir-c99`, or `sbir-gpu`.
- Any bug in `sbir-opt` (e.g., an unsound DCE or bad index remap) is immediately caught by the full TCB checkers (`rust_sbir_cli`, `c99_micro_gcc`, `c99_micro_clang`) and partial evaluators (`python_sbir_ref`, `cpp_host_ref`, `hip_gpu` on `E_EVAL`/`C_EVAL`/`C_REFL`/`W_NAT_OP`) at Gate 2.
- Any header stub emitted by `silicon-pipeline emit-stubs` carries `sorryAx` and is unconditionally blocked by `PolicyGate` before `.sbir` emission.
- `scripts/merge_train.py` only orchestrates shard gating and bisection; it never emits or signs verdicts itself, delegating all certificate acceptance to `quorum/sbir_quorum.py`.

## Compatibility

- **Zero changes to Lean 4 core type theory or `.olean` semantics:** `SymGraph`, `ElabProfile`, and `HeaderStub` use standard `Lean.Environment` and `Meta` APIs (`Init` / `Lean` only, zero Mathlib).
- **Backward-compatible `.sbir` v1 wire format:** `sbir-opt` reads and writes standard `SBIR\x00\x00v1` binaries with zero wire-format changes.
- **Platform-agnostic orchestration:** `scripts/merge_train.py` uses pure Python 3 stdlib and runs identically on Windows and Linux CI.

## Alternatives Considered

1. **Sequential single-PR merge queue:** Simple, but throughput degrades linearly with shard failure rate ($O(N)$ full rebuilds instead of $O(\log N)$ bisection).
2. **Putting LTO compaction inside `sbir-core`:** Would enlarge the TCB and couple optimization passes to soundness verification. Keeping `sbir-opt` untrusted preserves the frozen `7,848`-raw-LoC (`7,161`-code-LoC) Rust micro-TCB.
3. **Text-based diffing of `.lean` files for Gate 0:** Misses implicit `variable (...)` binders, alpha-equivalent renamings, and `@[simp]` / `instance` attribute changes that only exist in the elaborated `Environment`.

## `leanprover/lean4` RFC Evaluation Criteria

1. **User Experience:** Faster parallel builds via header stubs, instant feedback on accidental `@[simp]`/`instance` breakage, and automatic isolation of bad shards in large multi-author or AI-assisted PR trains.
2. **Beneficiaries:** Mathlib maintainers, large verification monorepos, proof registries, and multi-agent formalization pipelines.
3. **Community Feedback Plan:** Share `SymGraph` JSON schema, `.sbprof` contract format, and `sbir-opt` compaction benchmarks on Lean Zulip (`#lean4-dev` and `#lake`) alongside `RFC-001`–`RFC-003`.
4. **Maintainability:** All five guardrails are modular, opt-in, and completely decoupled from Lean's kernel C++ codebase and external checker TCBs.
