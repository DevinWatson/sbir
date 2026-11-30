# Lean 4.37 `Init` Scale Lowering & Compaction Report

## Overview

Phase 8 Track 2 exercises `lean-silicon-ir` against Lean 4.37's real `Init` environment (`Init.Prelude`, `Init.Core`, `Init.Logic`, `Init.Data.Bool`, `Init.Data.Nat`, etc.) using a deterministic corpus sweeper ([`InitCorpus.lean`](../lean/SiliconIR/Lower/InitCorpus.lean) + [`SiliconInitBench.lean`](../lean/SiliconInitBench.lean)).

Every lowered declaration passes `PolicyGate` (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `_native.native_decide.ax_*`, `unsafe`, `partial`, `@[implemented_by]`, and non-standard axioms are rejected), strips binder names, `Expr.mdata`, and `EnvExtension` state into an untrusted sidecar, performs zeta-substitution on `Expr.letE`, and emits a self-contained Core `.sbir` v1 binary certificate with explicit `STEPS` typing proofs (`T_SORT`, `T_BVAR`, `T_CONST`, `T_APP`, `T_LAM`, `T_PI`, `S_INST`, `S_LEVEL_INST`, `D_DECL`) and `DEP_INDUCTIVE`/`DEP_CTOR`/`DEP_REC` declarations.

## Reproducible Commands

```powershell
# 1. Build and run the Lean 4.37 Init corpus sweeper
lake build silicon-init-bench
lake env .\.lake\build\bin\silicon-init-bench.exe init_corpus_out

# 2. Verify all 150 emitted .sbir certificates across all 4 independent checkers
foreach ($f in Get-ChildItem init_corpus_out/*.sbir) {
  .\checker\target\release\sbir-cli.exe verify $f.FullName
  python ref-checker/sbir_ref.py $f.FullName
  .\checker\sbir-c99\build\sbir_micro_gcc.exe $f.FullName
  .\checker\sbir-gpu\build\sbir_host_ref.exe $f.FullName
}

# 3. Compact the entire corpus with sbir-opt and re-verify
New-Item -ItemType Directory -Force init_corpus_opt | Out-Null
foreach ($f in Get-ChildItem init_corpus_out/*.sbir) {
  $optOut = Join-Path (Resolve-Path init_corpus_opt) $f.Name
  .\tools\sbir-opt\target\release\sbir-opt.exe optimize $f.FullName $optOut
  .\checker\target\release\sbir-cli.exe verify $optOut
}

# 4. Rebuild sbir-cli and verify all 10 Lean Kernel Arena NDJSON tests
cd checker; cargo build --release -p sbir-cli; cd ..
foreach ($f in Get-ChildItem arena/tests/*.ndjson) {
  .\checker\target\release\sbir-cli.exe verify $f.FullName
  Get-Content -Raw $f.FullName | .\checker\target\release\sbir-cli.exe --arena
}
```

## Corpus Sweep Metrics (`init_corpus_out/manifest.json`)

- **Total `Init` declarations scanned:** `7,428`
- **Total lowered into Core `.sbir` v1:** `150`
  - **Inductives (`DEP_INDUCTIVE` + `DEP_CTOR` + `DEP_REC`):** `83` (including `True`, `False`, `PUnit`, `Empty`, `PEmpty`, `Bool`, `And`, `Or`, `Prod`, `PProd`, `Sum`, `PSum`, `Option`, `Nat`, `Eq`, `HEq`, `Exists`, `Subtype`, `Sigma`, `PSigma`, `Ordering`, `Decidable`, etc.)
  - **Definitions (`DEP_DEF`):** `43` (including `id`, `Function.comp`, `Function.const`, `flip`, etc.)
  - **Theorems (`DEP_THM`):** `22` (including `absurd`, `congrArg`, `congrFun`, `congr`, `Eq.symm`, `Eq.trans`, `Eq.mp`, `Eq.mpr`, `Eq.ndrec`, `And.left`, `And.right`, `true_and`, `and_true`, `false_or`, `or_false`, `not_false_eq_true`, `Bool.not_not`, `Bool.and_comm`, `Bool.or_comm`, etc.)
  - **Constructors (`DEP_CTOR`):** `2` (`Or.inl`, `Or.inr`)

### Skip Breakdown (`7,278` scanned candidates skipped)

| Skip Reason | Count | Explanation |
|---|---:|---|
| `policy_gate_rejected` | 5,662 | Transitive closure uses `unsafe`, `partial`, `@[implemented_by]`, or non-standard/opaque/compiler axioms |
| `needs_conversion_rule` | 1,180 | Proof term's inferred type is definitionally equal to target type via beta/iota/delta reduction rather than structural equality (requires `T_CONV` emission) |
| `other` | 188 | Other lowering constraints (e.g. `NODE_LIT_NAT` in proof terms, unsupported subexpressions) |
| `uses_quot` | 84 | Depends on `Quot` / `Quot.mk` / `Quot.lift` / `Quot.ind` (deferred in `InitCorpus` step emitter) |
| `unsupported_decl_kind` | 76 | `opaqueInfo` or other non-definitional declarations |
| `uses_proj` | 53 | Structure projection `Expr.proj` inside proof terms (requires `T_PROJ` step emission) |
| `prop_large_elim_nonprop_field` | 24 | Subsingleton `Prop` inductives (e.g. `Acc`) whose constructor has a `Sort u`-typed parameter field, which `sbir-inductive` rejects under `InvalidLargeElimOnProp` |
| `needs_delta_unfolding_in_app` | 11 | Function head type is a defined constant (e.g. `Not P`) rather than syntactically `NODE_PI` |

## 4-Checker Parity Results

All `150` lowered `.sbir` certificates in `init_corpus_out/` were verified independently across all 4 checkers:

| Checker | Implementation | Total | `ACCEPT (0)` | Non-Accept | Disagreements |
|---|---|---:|---:|---:|---:|
| `sbir-cli.exe verify` | Rust (`sbir-core` + `sbir-inductive`) | 150 | 150 | 0 | 0 |
| `sbir_ref.py` | Python (clean-room reference) | 150 | 150 | 0 | 0 |
| `sbir_micro_gcc.exe` | Strict ISO C99 | 150 | 150 | 0 | 0 |
| `sbir_host_ref.exe` | Host C++ | 150 | 150 | 0 | 0 |

## `sbir-opt` Compaction Results (`init_corpus_opt/`)

Running `sbir-opt.exe optimize` across all `150` certificates in `init_corpus_out/`:

- **Pre-LTO total size:** `3,770,320` bytes (`3.60` MiB)
- **Post-LTO total size:** `1,406,848` bytes (`1.34` MiB)
- **Aggregate byte savings:** `2,363,472` bytes (**`62.69%`** reduction)
- **Post-LTO re-verification (`sbir-cli.exe verify`):** **`150 / 150` `ACCEPT (0)`**, `0` failures

## Arena NDJSON Adapter Extensions (`checker/sbir-cli/src/arena_ndjson.rs`)

Extended `arena_ndjson.rs` to:
- Strip `mdata` expression wrappers (`ExportExpr::MData`) outside Core `.sbir`
- Lower `quot` NDJSON declarations (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`) into `DEP_QUOT`

Rebuilt `sbir-cli --release` and verified all `10 / 10` existing `arena/tests/*.ndjson` fixtures under both `sbir-cli verify` and `sbir-cli --arena`:
- `valid_poly_identity.ndjson`, `valid_prop_id.ndjson`: `0` (`ACCEPT`)
- `decline_string_literal.ndjson`: `2` (`INCONCLUSIVE` / `DECLINED`)
- `invalid_exists_prop_proj.ndjson`, `invalid_native_decide_437.ndjson`, `invalid_non_positive_inductive.ndjson`, `invalid_of_reduce_bool.ndjson`, `invalid_sorry_ax.ndjson`, `invalid_trust_compiler.ndjson`, `invalid_universe_cycle_type_in_type.ndjson`: `1` (`REJECT`)

## Covered vs. Open Lean `Init` Features

- **Covered:** Closed core CIC (`Sort`, `BVar`, `Const` mono + universe-polymorphic `S_LEVEL_INST`, `App` + `S_INST`, `Lam`, `Pi`), `Expr.letE` zeta-substitution, `Expr.mdata` stripping, binder-name/EnvExtension stripping, single-inductive families (`DEP_INDUCTIVE`, `DEP_CTOR`, `DEP_REC`) with positivity/universe/subsingleton checks, and `PolicyGate` boundary enforcement.
- **Open (future work):**
  1. `T_CONV` proof-step emission for beta/delta/iota definitional equality (`1,180` skipped `Init` theorems/defs).
  2. `T_PROJ` step emission for `Expr.proj` (`53` skipped) and `T_LIT_NAT` for `Nat` literals in proof terms.
  3. `DEP_QUOT` step lowering in `InitCorpus.lean` (`84` skipped; already supported in `sbir-core` and `arena_ndjson.rs`).
  4. Mutual inductive families (`iv.all.length > 1`) and `Acc`-style `Prop` inductives with `Sort u`-typed parameter fields in `sbir-inductive`.
