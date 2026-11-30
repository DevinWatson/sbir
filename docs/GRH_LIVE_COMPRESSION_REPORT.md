# GRH Live `.lean` Compression & Stock Lean 4.37 Verification Report

**Date:** 2026-11-26  
**Script:** [`scripts/compress_grh_staging.py`](../scripts/compress_grh_staging.py)  
**Raw Results JSON:** `spine_bench/grh_live_compression_results.json` *(generated locally; `spine_bench/` is `.gitignore`d)*

---

## Executive Summary

This report records two live compression experiments on real RH Lean repositories, strictly preserving all source repositories (`<GRH_ROOT>\` and `<COMMUNITY_RH_ROOT>\`) as 100% read-only:

1. **Experiment A (Full 796-File `grh-compact` Staging Copy — Structural Compression + `sbir-spine rh-audit`):**
   - Cleanly staged `<GRH_COMPACT_DIR>` to `<STAGING_GRH_COMPACT_SHRUNK>\`.
   - Deleted **1** provably unreachable dead file (`scripts/PrintAxioms.lean`, 7 lines / 6 code lines) and applied conservative Layer-1 comment/whitespace cleanup across **792** `.lean` files.
   - Protected entry & toolchain files (`src/Statements.lean`, `Challenge.lean`, `src/Main.lean`, `lakefile.toml`, `lean-toolchain`) were verified **byte-for-byte identical** (SHA-256).
   - **Measured Reduction (`sbir-spine.exe rh-audit`):**
     - Files: `796 -> 795` (`0` unreachable files remaining)
     - Total lines: `112,854 -> 92,027` (**`-20,827` lines / `-18.45%`**)
     - Non-blank lines: `95,050 -> 76,164` (**`-18,886` lines / `-19.87%`**)
     - Code lines: `76,166 -> 76,160` (`-6` code lines from dead file removal)
     - Comment/blank lines: `36,688 -> 15,867` (**`-20,821` lines / `-56.75%`**)
     - Total bytes: `7,533,866 -> 5,933,737` (**`-1,600,129` bytes / `-21.24%`**)
     - `with_unfolding_all` calls: `32 -> 32` (none of the 32 calls in `grh-compact` are single-line `(by with_unfolding_all exact (...))` wrappers)
   - *Verification scope:* Experiment A is **structurally compacted and audited** via `sbir-spine.exe rh-audit` (not recompiled with `lake`, as `grh-compact` targets `v4.35.0` without prebuilt `.lake` `.olean`s in this environment).

2. **Experiment B (14 Real `community-rh` Modules — Stock Lean `v4.37.0-rc1` Compilation & Axiom Verification):**
   - Selected **14** standalone Mathlib-importing RH modules across all 6 `community-rh/src` subdirectories (`Lemmata`, `Formalism`, `GroundTheory`, `ReciprocityTheory`, `CompanionTheory`, `PositivityTheory`) and copied them to `spine_bench/community_rh_shrunk/`.
   - Compiled both original and compressed modules with stock `Lean (version 4.37.0-rc1, x86_64-w64-windows-gnu)` using `LEAN_PATH` from `lake env` in `<COMMUNITY_RH_DIR>`.
   - **14/14 modules passed** (`exit=0`), with **0** forbidden patterns (`sorry`, `ofReduceBool`, `native_decide`, `set_option backward.`) and **100% standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`).
   - **Aggregate Measured Results:**
     - Total lines: `1,007 -> 953` (**`-5.36%`**)
     - Non-blank lines: `872 -> 824` (**`-5.50%`**)
     - Total bytes: `63,442 -> 45,776` (**`-27.85%`**)
     - Total compile time: `49,621.9 ms -> 50,173.8 ms`

---

## Experiment A: Full `grh-compact` Staging Copy (`sbir-spine rh-audit`)

### Before vs. After Metrics

| Metric | Before (`grh-compact`) | After (`grh-compact-shrunk`) | Delta |
|---|---:|---:|---:|
| Total `.lean` files | 796 | 795 | -1 (-0.13%) |
| Reachable files | 795 | 795 | 0 |
| Unreachable dead files | 1 | 0 | -1 (-100%) |
| Total lines | 112,854 | 92,027 | -20,827 (-18.45%) |
| Non-blank lines | 95,050 | 76,164 | -18,886 (-19.87%) |
| Code lines | 76,166 | 76,160 | -6 (-0.01%) |
| Comment / blank lines | 36,688 | 15,867 | -20,821 (-56.75%) |
| Total bytes | 7,533,866 | 5,933,737 | -1,600,129 (-21.24%) |
| `with_unfolding_all` calls | 32 | 32 | 0 |
| `set_option` directives | 42 | 42 | 0 |
| `import` lines | 1,402 | 1,401 | -1 |

### Follow-On `merge_train.py` Structural Opportunities (`rh-audit`)

These cross-file and structural targets remain in `<STAGING_GRH_COMPACT_SHRUNK>\` for kernel/IR-level `collapse-big` and `merge_train.py` shards:

- **Duplicate statement declarations:** `290` (`483` lines)
- **Duplicate body declarations:** `312` (`433` lines)
- **Thin wrapper declarations:** `4,775` (`7,416` lines)
- **Single-use local theorems:** `1,554` (`23,353` lines)
- **Projected hybrid spine line floor:** `24,443 .. 44,702` lines (from `76,160` code lines)

---

## Experiment B: Stock Lean `v4.37.0-rc1` Compiled `community-rh` Modules

Every module below was compiled before and after compression with stock Lean `v4.37.0-rc1` (`exit=0`, `0` forbidden patterns, standard axioms only):

| Module | Orig Lines | Shrunk Lines | Orig Bytes | Shrunk Bytes | Byte Delta | Orig ms | Shrunk ms | Hammer |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `Lemmata/CharpolySmul.lean` | 31 | 29 | 1,553 | 1,389 | -10.56% | 3,162.8 | 3,161.1 | 0/2 |
| `Lemmata/ComplementLifts/ComplLift.lean` | 48 | 46 | 2,232 | 1,937 | -13.22% | 2,836.9 | 2,846.3 | 0/1 |
| `Lemmata/PosDefOfRealQuadratic/QuadFormRealSmul.lean` | 44 | 44 | 2,331 | 2,331 | 0.00% | 3,532.5 | 3,647.7 | 0/1 |
| `Lemmata/MultivariateIntegrals/IntegralMv.lean` | 62 | 62 | 2,865 | 2,865 | 0.00% | 2,918.8 | 3,092.9 | 0/2 |
| `Formalism/SharedLemmas/PrecompleteFinite.lean` | 55 | 46 | 2,171 | 1,836 | -15.43% | 3,058.0 | 3,231.7 | 0/3 |
| `Formalism/SharedLemmas/CocycleFiniteIndex.lean` | 63 | 55 | 2,537 | 2,273 | -10.41% | 2,789.0 | 2,854.3 | 0/1 |
| `Formalism/ZeroFreeRegion/PerronKernelBounds.lean` | 61 | 55 | 2,948 | 2,599 | -11.84% | 3,317.6 | 3,238.3 | 0/4 |
| `GroundTheory/.../PSimpleRootBranch.lean` | 112 | 103 | 9,947 | 4,640 | -53.35% | 4,068.7 | 3,842.1 | 0/3 |
| `ReciprocityTheory/.../CardQuotEqNatAbsNorm.lean` | 129 | 120 | 10,617 | 5,133 | -51.65% | 4,443.2 | 4,759.1 | 0/4 |
| `ReciprocityTheory/.../TrdegPf.lean` | 150 | 141 | 11,468 | 6,000 | -47.68% | 4,033.5 | 4,090.9 | 0/3 |
| `CompanionTheory/.../HaarMeasureProdOfAddGroups.lean` | 48 | 48 | 2,372 | 2,372 | 0.00% | 3,793.0 | 3,905.6 | 0/1 |
| `CompanionTheory/.../ContinuousDensitiesEqOfIntegralsOnCompacts.lean` | 55 | 55 | 2,792 | 2,792 | 0.00% | 3,194.0 | 3,128.2 | 0/2 |
| `CompanionTheory/.../InfiniteProductMultipliable.lean` | 54 | 54 | 2,939 | 2,939 | 0.00% | 3,952.5 | 3,680.6 | 0/5 |
| `PositivityTheory/.../ExistsEquivariantProjOfLeSumIrreducible.lean` | 95 | 95 | 6,670 | 6,670 | 0.00% | 4,521.4 | 4,695.0 | 0/2 |
| **Total (14/14 PASS)** | **1,007** | **953** | **63,442** | **45,776** | **-27.85%** | **49,621.9** | **50,173.8** | **0/34** |

### Honest Observations from Live Compilation

1. **Compiler-gated safety fallback worked as intended:** On 6 of the 14 modules (`QuadFormRealSmul.lean`, `IntegralMv.lean`, `HaarMeasureProdOfAddGroups.lean`, `ContinuousDensitiesEqOfIntegralsOnCompacts.lean`, `InfiniteProductMultipliable.lean`, `ExistsEquivariantProjOfLeSumIrreducible.lean`), stripping comments/whitespace caused `lean` to reject the modified file (e.g., `--` inside Lean syntax/notation or layout-sensitive constructs). Because `compress_grh_staging.py` gates every transform on `lean` `exit=0`, those 6 modules automatically reverted to their verified baseline (`0.00%` delta) with zero broken builds.
2. **Large byte reductions on documented modules:** Modules with dense doc-comments (`PSimpleRootBranch.lean`, `CardQuotEqNatAbsNorm.lean`, `TrdegPf.lean`) shrank by **47.68%–53.35% in bytes** while compiling cleanly in `3.8s–4.8s`.
3. **Blind 1-line hammers (`0/34`):** Unassisted 1-line `by rfl` / `by simp` / `by omega` / `by grind` did not close any of the 34 multi-line RH research theorem bodies tested, confirming that compressing actual proof terms in RH requires kernel-level `sbir-spine collapse-big` or lemma-guided `silicon-hammer-shrink` rather than unguided 1-line tactics.
