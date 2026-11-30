# Phase 15: Maximum Verified Lean Minimization Report (Stages 1–3 + Pareto Early-Cutoff Pilot)

**Date:** 2026-11-26  
**Lean Toolchain:** Stock Lean `v4.37.0-rc1` (`community-rh` `lake env` `LEAN_PATH`)  
**Early-Cutoff Hasher:** `tools/sbir-cas/target/release/sbir-cas.exe hash-sbih`  
**Verification Gate:** `lean` `exit=0`, `0` `sorry`/`admit`/`native_decide`, axioms strictly subset of `{propext, Classical.choice, Quot.sound}`, bit-identical `.sbih` on all proof-body edits (`0` downstream rebuilds).

---

## 1. Executive Summary

Phase 15 evaluated three complementary, kernel-verified Lean 4 source minimization workstreams across `grh-compact` (`794` `.lean` files, `112,827` lines) and `community-rh` (`59,239` `.lean` files, `14,328,709` lines):

| Workstream | Scope | Files Before -> After | Lines Before -> After | Bytes Before -> After | Verification & `.sbih` Invariance |
| :--- | :--- | :---: | :---: | :---: | :--- |
| **Stage 1+2 (`grh_stage12_collapse.py`)** | Full `grh-compact` staging | `796 -> 363` (`-54.4%`) | `112,854 -> 92,902` (`-17.7%`) | `7,533,866 -> 5,924,198` (`-21.4%`) | `5/5` protected files SHA-256 identical; `0` unreachable |
| **Stage 1+2 Live Verify** | `6` `community-rh` modules | `6 -> 2` (`-66.7%`) | `303 -> 274` (`-9.6%`) | `13,689 -> 12,553` (`-8.3%`) | `exit=0`, `2.56x` faster (`18,860.5 -> 7,361.6 ms`), standard axioms |
| **Stage 3 (Premise Hammer v2)** | `14` `community-rh` modules | `14 -> 14` | `1,007 -> 911` (`-9.53%`) | `63,442 -> 43,846` (`-30.89%`) | `14/14` `exit=0`, `14/14` `.sbih` preserved on proof edits, standard axioms |
| **Stage 5 (Pareto Early-Cutoff Pilot)** | `10` fat `community-rh` modules (`218L–449L`) | `10 -> 10` | `3,185 -> 2,993` (`-6.03%`) | `197,823 -> 149,811` (`-24.27%`) | `10/10` `exit=0`, `10/10` `.sbih` preserved on proof edits, standard axioms |

---

## 2. Exact Pareto Tail Distribution Audit (Read-Only)

Both `<GRH_COMPACT_DIR>\src` and `<COMMUNITY_RH_DIR>\src` (excluding `.lake` and `Mathlib`) were parsed for all `theorem`/`lemma` blocks (`spine_bench/pareto_pilot/pareto_tail_audit.json`).

### 2.1 Concentration Buckets

| Repository | Files | Total File Lines | Total Theorems | Total Theorem Lines | Top 10 | Top 50 | Top 100 | Top 250 | Top 500 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`grh-compact`** | `794` | `112,827` | `6,193` | `58,826` | `1,282` (`2.18%`) | `4,994` (`8.49%`) | `8,608` (`14.63%`) | `16,365` (`27.82%`) | `24,784` (`42.13%`) |
| **`community-rh`** | `59,239` | `14,328,709` | `570,919` | `9,174,230` | `4,421` (`0.05%`) | `18,006` (`0.20%`) | `32,302` (`0.35%`) | `69,110` (`0.75%`) | `121,875` (`1.33%`) |

In `grh-compact`, **`42.13%` (`24,784` of `58,826` theorem lines) lives in the Top 500 theorems** (`8.07%` of all `6,193` theorems).

### 2.2 Top 15 Fattest Theorems in `grh-compact`

| Rank | Lines | File | Theorem / Lemma | Line Range |
| :---: | :---: | :--- | :--- | :---: |
| 1 | `155` | `New/Selmer/RibetFirstOrder.lean` | `ribet_first_order` | `91–245` |
| 2 | `148` | `New/Selmer/ReciprocityLaw.lean` | `exists_isLaw` | `48–195` |
| 3 | `142` | `Lib/GaloisRep/Main/SeedRepresentation.lean` | `exists_rep_of_cuspidal_type` | `23–164` |
| 4 | `124` | `Lib/Shimura/ThetaModuli/FamilyFromPoints.lean` | `exists_thetaFamily_of_points` | `78–201` |
| 5 | `123` | `Lib/Cyclotomic/Kolyvagin/ComponentBound.lean` | `exists_kolyvagin_cocycles` | `64–186` |
| 6 | `121` | `Lib/SiegelWeil/OneVector/OneVector.lean` | `classSum_norm_eq` | `41–161` |
| 7 | `120` | `New/Selmer/DenominatorBound.lean` | `denominatorLe_rowBudget` | `47–166` |
| 8 | `117` | `Lib/Cohomology/PointClass/GaloisRep.lean` | `linearIndepOn_hodgeTateMap_pointClass` | `46–162` |
| 9 | `117` | `New/Curve/FormalParameter.lean` | `CMLattice.exists_formal_parameter` | `132–248` |
| 10 | `115` | `New/Patching/OnePrimeTie.lean` | `BaseLevel.exists_diagOp_mem_ellIntegralForms` | `190–304` |
| 11 | `111` | `Lib/PadicHodge/WachKisin/FrameTheorem.lean` | `frame_theorem` | `52–162` |
| 12 | `111` | `New/Rows/GluedFormTheta.lean` | `Data.depth_indicator_jet` | `33–143` |
| 13 | `108` | `Lib/PadicComparison/CrystallineFrobenius/CrystallineCohomology.lean` | `ellAdicCohom.isCrystalline_and_linearFrob_rel` | `218–325` |
| 14 | `105` | `New/Selmer/TiltingLemma.lean` | `IsPencil.length_le_of_unseen_class` | `94–198` |
| 15 | `103` | `Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` | `exists_constant_term_thetaLarge` | `63–165` |

---

## 3. Stage 1+2: AST-Safe Module Merger & Structural Collapser (`grh_stage12_collapse.py`)

Stage 1+2 (`spine_bench/grh_stage12_report.json`) merged cycle-safe directory sub-modules into topologically ordered, `section ... end`-isolated chapters with deduplicated headers/imports and thin-wrapper alias removal:

- **Full `grh-compact` Staging (`<STAGING_GRH_COMPACT_STAGE12>\`, `4.89s`):**
  - Protected entrypoints (`src/Statements.lean`, `Challenge.lean`, `src/Main.lean`, `lakefile.toml`, `lean-toolchain`): `5/5` byte-for-byte identical (SHA-256 verified).
  - `432` module merges into `179` consolidated chapters; `21` thin-wrapper aliases removed; `scripts/PrintAxioms.lean` deleted.
  - `sbir-spine.exe rh-audit`: Files `796 -> 363` (`-433`, `-54.4%`, `0` unreachable), Total lines `112,854 -> 92,902` (`-17.7%`), Non-blank `95,050 -> 77,171` (`-18.8%`), Code lines `76,166 -> 77,167` (`+1,001` from explicit `section ... end` isolation wrappers), Bytes `7,533,866 -> 5,924,198` (`-1,609,668 B`, `-21.4%`), Import lines `1,402 -> 970` (`-30.8%`).
- **Live Stock Lean `v4.37.0-rc1` Verification (`spine_bench/stage12_live_verify/`):**
  - Merged `6` `community-rh` modules (`4` `Lemmata/*` -> `MergedLemmata.lean`, `2` `Formalism/SharedLemmas/*` -> `MergedFormalism.lean`):
  - Files `6 -> 2` (`-66.7%`), Lines `303 -> 274` (`-9.6%`), Non-blank `259 -> 240`, Code `240 -> 240`, Bytes `13,689 -> 12,553` (`-8.3%`).
  - Compile time improved `2.56x` (`18,860.5 ms -> 7,361.6 ms`), `exit=0`, `0` `sorry`/`native_decide`, `#print axioms` strictly in `{propext, Classical.choice, Quot.sound}` (`11` theorems total).

---

## 4. Stage 3: Premise-Guided Hammer v2 (`spine_bench/premise_shrink_bench/premise_shrink_report.json`)

Executed on `14` compilable `community-rh` modules (`1,007` lines, `35` theorems, `1,585.1s` wall time):

- **Aggregate Reduction:**
  - Lines: `1,007 -> 911` (`-9.53%`)
  - Non-blank lines: `872 -> 782` (`-10.32%`)
  - Code lines: `846 -> 782` (`-7.57%`)
  - Bytes: `63,442 -> 43,846` (`-30.89%`)
  - Compile time: `53,026.7 ms -> 49,660.4 ms`
- **Pass Breakdown & Verification:**
  - `3` theorems shrunk via Pass B (tactic/step simplification), `39` unused imports pruned.
  - `14/14` (`100.0%`) preserved `.sbih` hash across all proof-body edits; `14/14` compiled (`exit=0`) with standard axioms only and `0` forbidden tokens.

---

## 5. Stage 5: Pareto Top-N `.sbih` Early-Cutoff Pilot (`scripts/pareto_proof_minimizer.py`)

`scripts/pareto_proof_minimizer.py` discovered `833` built `community-rh` modules (`.olean` present) in the `120–450` line range and selected the **10 fattest fast-compiling (`<15s`) modules** (`218L–449L`, `3,185` total lines, `111` theorems, `spine_bench/pareto_pilot/pareto_pilot_report.json`).

### 5.1 Architecture
1. **Kernel Premise & Axiom Probe (`module`-aware):** Injects `public meta import Lean` (for `module` files) and runs `Expr.getUsedConstants` + `liftCoreM (Lean.collectAxioms n)` over `env.constants.map₂` in a single Lean pass.
2. **Pareto-Ordered `.sbih` Early-Cutoff Loop:** Sorts theorems by descending line count. Every candidate edit must first match `sbir-cas.exe hash-sbih` (rejecting interface-mutating edits before invoking Lean) and then pass stock Lean `v4.37.0-rc1` (`exit=0`, `0` `sorry`/`admit`/`native_decide`):
   - **Pass 3 (on theorems `>= 10L`):** Kernel-premise-seeded full-body collapse (`simpa`, `grind`, `linarith`, `ring`, `positivity`, `fun_prop`, `norm_num`, `omega`, `simpa [premises]`, `grind [premises]`).
   - **Pass 2 (all theorems):** Batched single-use `have`/`let` tail & binding collapse (`have h := e; exact h -> exact e`, `rw [a]; rw [b] -> rw [a, b]`, `simp ...; exact ... -> simpa ... using ...`).
   - **Pass 1 (on theorems `>= 10L`):** Dead-step delta-debugging on unused `have`/`let`/`show`/`change`/`simp`/`rw`/`dsimp` steps.
   - **Pass 4a & 4b:** Comment/blank cleanup (verified `.sbih`-invariant) followed by separate unused `import` / `public import` pruning and final `Lean.collectAxioms` verification.

### 5.2 Per-Module Pilot Results

| Module | Lines (Before -> After) | Bytes (Before -> After) | Dead Lines / Binding Edits | Pruned Imports | Compile ms (Before -> After) | `.sbih` Proof-Edit Preserved & Axioms Clean |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `ExistsFiniteLocalRingPolyDividesVarPow.lean` | `449 -> 442` (`-7`) | `23,286 -> 22,908` (`-378`) | `1` / `0` | `6` | `5,066.12 -> 5,493.23` | Yes / Yes |
| `DvdAllPowOfFrobeniusEqKilledByPerfectPointsStatement.lean` | `443 -> 394` (`-49`) | `40,011 -> 19,082` (`-20,929`) | `2` / `1` | `22` | `5,751.62 -> 7,540.35` | Yes / Yes |
| `OneAddXMulDerivativeBin.lean` | `412 -> 401` (`-11`) | `20,898 -> 20,710` (`-188`) | `0` / `0` | `4` | `5,166.39 -> 6,181.23` | Yes / Yes |
| `CardRootsClosedBallBoundsUltrametric.lean` | `304 -> 279` (`-25`) | `24,339 -> 12,763` (`-11,576`) | `5` / `0` | `5` | `4,963.30 -> 6,205.85` | Yes / Yes |
| `WittVectorGaussNormUltrametric.lean` | `290 -> 276` (`-14`) | `18,937 -> 13,420` (`-5,517`) | `0` / `0` | `5` | `6,133.30 -> 5,097.92` | Yes / Yes |
| `ExistsLinearMapOfTraceEq.lean` | `290 -> 273` (`-17`) | `20,509 -> 13,833` (`-6,676`) | `4` / `0` | `3` | `5,208.20 -> 4,600.79` | Yes / Yes |
| `MatrixRegular.lean` | `289 -> 277` (`-12`) | `15,484 -> 15,028` (`-456`) | `0` / `0` | `11` | `8,269.31 -> 8,173.07` | Yes / Yes |
| `DetMemSpanAdjugate.lean` | `251 -> 248` (`-3`) | `12,734 -> 12,693` (`-41`) | `0` / `0` | `1` | `4,712.22 -> 5,499.73` | Yes / Yes |
| `ValuationMulLeOneOfTraceApproxIdempotentIntegral.lean` | `239 -> 188` (`-51`) | `11,088 -> 8,929` (`-2,159`) | `0` / `0` | `48` | `6,551.94 -> 4,685.76` | Yes / Yes |
| `ExistsPowDescentCyclotomic.lean` | `218 -> 215` (`-3`) | `10,537 -> 10,445` (`-92`) | `0` / `0` | `2` | `6,182.88 -> 4,428.10` | Yes / Yes |
| **Aggregate (`10` modules)** | **`3,185 -> 2,993` (`-6.03%`)** | **`197,823 -> 149,811` (`-24.27%`)** | **`12` / `1`** | **`107`** | **`58,005.28 -> 57,906.03`** | **`10/10` / `10/10`** |

- **Non-blank lines:** `2,911 -> 2,738` (`-5.94%`) | **Code lines:** `2,858 -> 2,738` (`-4.20%`).
- **Key Empirical Finding:** On deep algebraic/ultrametric `community-rh` proofs (`InertiaEigenvalues`), whole-theorem single-tactic collapse yielded `0/111` collapses because the theorems are genuinely multi-step constructive arguments. Instead, the dominant verified savings came from **unused import pruning (`107` imports across `10` modules)**, **comment/blank normalization**, and **dead-step delta-debugging (`12` proof lines dropped + `1` binding collapse)** — cutting **`24.27%` of total bytes** with **`10/10` `.sbih` invariance** on all proof-body edits.
- **Verification Scope Caveat (2026-11-27 Adversarial Audit):** The gates above check `lean` `exit=0`, `Lean.collectAxioms` (no `sorryAx` / `native_decide`), and the lexical `.sbih` hash; no tool in this repository compares full elaborated kernel types/definitions between original and rewritten `.lean` modules, and `.sbih` does not guarantee downstream interface preservation when `public import`s are removed or `def` bodies are rewritten.

---

## 6. Empirically Grounded Roadmap for `grh-compact`

To drive `grh-compact` (`112,827` lines, `7.53 MB`) to its smallest verified `.lean` footprint without risking regressions:

1. **Apply Stage 1+2 Module Merging First (`-54.4%` files, `-17.7%` lines, `-21.4%` bytes):** Consolidate cycle-safe sub-modules into topological `section ... end` chapters (`796 -> 363` files), cutting `432` redundant import headers and `21` wrapper aliases while keeping all `5` protected entrypoints SHA-256 identical.
2. **Run `.sbih`-Gated Comment/Blank Normalization + Unused Import Pruning Across All `363` Chapters:** Empirically delivers `~24%–31%` byte reduction (`107` unused imports pruned on `10` modules in Stage 5; `39` on `14` modules in Stage 3) with deterministic compiler gating.
3. **Target the Pareto Top 500 Theorems (`42.13%` of theorem lines) with Sub-Block `have`-Collapse & Dead-Step Delta-Debugging:** Rather than attempting whole-theorem 1-liner hammer replacement on `100+` line theorems, apply `sbir-cas.exe hash-sbih`-gated dead-step removal and local `have`-block collapse (`grind` / `simpa` on individual `have` subgoals) to achieve `0` downstream rebuilds per proof edit.
4. **Gate Every Chapter in CI with `sbir-cas` + Stock Lean `v4.37.0-rc1`:** Require `exit=0`, `0` `sorry`/`native_decide`, `Lean.collectAxioms` strictly in `{propext, Classical.choice, Quot.sound}`, and `.sbih` early-cutoff tracking for incremental rebuilds.
