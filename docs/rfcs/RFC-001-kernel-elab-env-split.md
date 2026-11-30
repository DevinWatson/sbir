# RFC: Separate Core Kernel Environment from Elaboration and Presentation Extensions

- **Target Repository:** `leanprover/lean4`
- **Issue Title:** `RFC: Separate Core Kernel Environment from Elaboration and Presentation Extensions`
- **Status:** Draft (backed by reference prototype in `lean-silicon-ir`)

## Motivation

Stock Lean 4 already separates public vs. private module artifacts via its `module` system (`v4.24+`, splitting `.olean` from `.olean.private`) and deserializes `.olean` compact regions via `mmap` (`src/runtime/compact.cpp`). However, Lean's `Environment` inside `.olean` still bundles kernel declarations (`ConstantInfo`), elaboration caches, `EnvExtension` tables, notation/delaborator tables, docstrings, and macro-scoped presentation metadata in a version-coupled snapshot. As external checkers (`leanchecker`, `Lean4Lean`, `nanoda`, `sbir-core`) and large-scale verification registries mature, this coupling creates recurring friction:

1. **Presentation leakage into kernel exports:** Macro-scoped names and `BinderInfo` metadata travel through `Expr` and `ConstantInfo`, causing avoidable export mismatches across independent checkers.
2. **Alpha-variant churn:** Changing a binder name, docstring, or elaboration attribute alters artifact hashes even when the kernel mathematical object is identical.
3. **Unnecessary load footprint for checking:** External verifiers must traverse or depend on elaboration-era packaging even though kernel verification needs zero global typeclass caches or `EnvExtension` state.

## Proposal

Introduce a clean, explicit split between:

1. **`CoreEnv` (Immutable Kernel Core):** Content-addressed declarations keyed by full `(kind, num_uparams, structural_type, structural_value, inductive_spec)` digests, with de Bruijn terms stripped of binder names, `BinderInfo`, `mdata`, and macro scopes.
2. **`ElabEnv` / Presentation Sidecar:** All `EnvExtension` tables, typeclass caches, attributes, notation, binder names, docstrings, and source spans stored in a separate strippable artifact layer outside the core hash.

### Reference Demonstration

In `lean-silicon-ir` ([StripEnv.lean](../../lean/SiliconIR/Lower/StripEnv.lean), [LowerTargets.lean](../../lean/SiliconIR/Examples/LowerTargets.lean)), two alpha-identical Lean `v4.37.0-rc1` theorems (`propIdA` with binders `A, a` and `propIdB` with binders `Hypothesis, proof`) lower to **bit-identical 2,128 B Core `.sbir` certificates** (identical SHA-256 `core_merkle_root` and `decl_digest`), while their `.sbview` presentation sidecars retain distinct binder names and reverse-diagnostic mappings.

## `leanprover/lean4` RFC Evaluation Criteria

1. **User Experience:** Faster incremental rebuilds when only docs/binder names/presentation change; cleaner, self-contained proof artifacts; zero change to surface Lean syntax or tactics.
2. **Beneficiaries:** Independent kernel authors (`Lean4Lean`, `nanoda`, Lean Kernel Arena), large formalization maintainers (Mathlib), and proof registries.
3. **Community Feedback Plan:** Discuss on Lean Zulip (`#lean4-dev` and `#Type theory`) alongside benchmarks from `lean-silicon-ir` and `lean-kernel-arena` before opening any implementation PR.
4. **Maintainability:** Reduces coupling between `src/kernel` and `src/Lean/Elab`; makes the exact trusted data boundary explicit in types and packaging rather than by convention.
