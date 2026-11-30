# Handoff Plan: Interactive Motion-Graphics Claude Artifact — *Proof Engineering & Kernel-Level Compression of Large Lean 4 Formalizations*

**Document Purpose:** Complete creative, technical, data, and engineering specification to hand to Claude (Artifacts runtime: single-file React/JSX + Tailwind + SVG/Canvas) to build an interactive, motion-graphics explainer grounded strictly in verified proof-engineering receipts — showing how an existing upstream formalization of RH/GRH (`community-rh` / `grh-compact`) elaborates into a billion-node Calculus of Inductive Constructions (CIC) DAG, how untrusted compression passes shrink both the kernel DAG and surface `.lean` code under the de Bruijn criterion, and how a separate clean-room `SBIR v1` micro-TCB prototype explores float-free binary verification.

---

## 1. Core Thesis, Honesty & Prior Art

- **Scope & Honesty (Required Framing):**
  - This work is **proof engineering and kernel-IR compiler optimization**, **not** novel mathematics. It proves no new theorem; it compresses and audits the upstream `community-rh` / `grh-compact` formalization (preserving every theorem statement) and re-checks the compressed kernel export with stock unmodified `con-ron`.
  - **Strict Track Separation (Never Conflate — Aligned with `README.md`!):**
    - **Track A (`SBIR v1` Micro-TCB Prototype — 14 Small Benchmark Certs):** The 16-byte `.sbir` binary format (dyadic balls, carry-less $\mathbb{F} _ 2[x]$ bitstrings), multi-compiler quorum (Rust + C99 full checkers; Python + C++/GPU partial evaluators on `E_EVAL`/`C_EVAL`/`C_REFL`/`W_NAT_OP`), AMD RX 7900 XTX GPU (`157.2k certs/s` on 10k-cert batch, `0` mismatches), CBMC (12/12 bounded primitive/header harnesses under `-DSBIR_BMC_SMALL_BOUNDS`), Kani (3/3 wire/SHA-256 harnesses), Coq (`9/9` closed on a 4-step minimal abstract spec), and Lean metatheory (`26/26` theorems on abstract subsets) verified **our 14 small `.sbir` unit/benchmark certificates**, *not* the RH proof.
    - **Track B (Full RH Scale — `lean4export` NDJSON + stock `con-ron` + Surface Compression):** The full `1.065B`-expression RH export was read/written as `lean4export` v3.1 NDJSON and verified **solely by stock unmodified `con-ron` (`exit=0`)**. Note: `con-ron` logs, input SHA-256, and `con-ron` commit are not in this repository.
- **Explicit Prior Art Citations:** Every pass builds on established formal-methods literature:
  - *Untrusted compressor + trusted checker:* **de Bruijn criterion**.
  - *Dead-code / reachability pruning:* standard backward cone pruning.
  - *$\alpha$-canonical dedup via de Bruijn indices:* hash-consing & proof-irrelevance deduplication (cf. *LEAN-GitHub*, arXiv:2407.17227).
  - *`Eq.symm`/`Eq.trans` & $\beta$/$\zeta$ contraction:* proof-term normalization justified by `Prop` proof irrelevance.
  - *Inlining & shared DAG emission:* proof-term compression (Berghofer & Nipkow, TPHOLs 2000; minimal-DAG compression, arXiv:2602.15511).
  - *"Tactics are decompressors":* Wiedijk's **de Bruijn factor**.
  - *Proof-body privacy for incremental builds:* Lean 4's built-in **Module System** (complemented here by external SHA-256 content-addressed caching in `sbir-cas`).
- **Central Non-Golfing Distinction:** Distinguish **formatting golf** (chaining tactics with `;` onto fewer lines while leaving the underlying proof DAG unchanged) from **structural & mathematical reduction** (removing unused imports/chapters, normalizing proof terms, deduplicating $\alpha$-identical lemmas, and rewriting verbose multi-step proofs into shorter mathematical arguments).

---

## 2. Visual & Motion-Graphics Direction ("Blackboard Meets Silicon Die")

- **Aesthetic:** Editorial mathematical monograph fused with systems telemetry (dark obsidian `#070B14`, hairline grids `#141D2E`, serif math typography + tabular monospace counters/digests).
- **Semantic Palette:**
  - Analytic Surface ($\zeta(s)$, $L(s, \chi)$): Violet (`#A78BFA`)
  - CIC Kernel Terms / `lean4export` Nodes: Cyan (`#22D3EE`)
  - Quotienting, Merging & Verified Pass (`exit=0`): Emerald (`#34D399`)
  - Eliminated Redundancy / Pruned Imports / Detours: Coral-Amber (`#FB7185` / `#FBBF24`)
  - Trust Boundary / `.sbih` Interface / Axioms: Gold (`#F59E0B`)
- **Controls:** Chapter rail + Cinematic Auto-Play + Step-by-step Scrubbers + **Mathematician / Systems Lens** toggle.

---

## 3. Seven-Act Motion-Graphics Storyboard

### Act I — The Analytic Target & Formal Statement Boundary
- Interactive complex $s$-plane ($0 < \mathrm{Re}(s) < 1$, critical line $\mathrm{Re}(s) = 1/2$, symmetry $s \leftrightarrow 1 - s$) transitioning into the **5 upstream RH/GRH headline theorems** justified in the `con-ron` verification runs:
  `riemannHypothesis`, `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`, `LFunction_eq_zero_re_of_isPrimitive`.
- Axiom bar locked in gold: strictly `{propext, Classical.choice, Quot.sound}` (`0` `sorry`).

### Act II — Elaboration & The de Bruijn Factor (Surface Lean vs. Kernel DAG)
- Visualizes **Wiedijk's de Bruijn factor**: how high-level Lean 4 tactics (`simp`, `ring`, `linarith`, typeclass synthesis) expand into massive explicit CIC proof terms (`Sort`, `Const`, `App`, `Lam`, `ForallE`, `LetE`, `Proj`, `BVar`).
- **Accurate Scale Breakdown (Explicitly Separating Mathlib from RH):**
  - Full `community-rh` workspace *including vendored Mathlib/Batteries/Aesop*: `59,248` files / `14,329,427` lines (`12,474,203` code lines).
  - RH-specific `grh-compact` repository alone: **`796` files / `112,854` lines (`76,166` code lines, `6,193` theorems)**.
  - Exported `lean4export` v3.1 kernel NDJSON (`solution.ndjson.zst`): `1,484,733` decls (`1,246,110` thms, `214,241` defs), **`1,065,214,335` (`1.065B`) `Expr` nodes**, `61.57 GiB` raw (`7.70 GiB` `.zst`).
- *(Note: Clearly label `SBIR v1` 16-byte binary atoms as **Track A's separate prototype** shown in Act VII — NOT the wire format used on Track B's RH NDJSON export.)*

### Act III — Formatting Golf vs. Structural Complexity Reduction
- Side-by-side interactive split:
  - **Left ("Formatting Golf"):** Semicolon-packing reduces line count visually while leaving the elaborated kernel `Expr` DAG (`1.065B` nodes) untouched (note explicitly: no raw uncompressed `con-ron` check time was measured).
  - **Right ("Structural & Mathematical Reduction"):** Shows genuine reductions along four axes: $\alpha$-deduplication, equational/$\beta$/$\zeta$ normalization, chapter & import consolidation, and Layer-5 mathematical proof rewriting.

### Act IV — Kernel-Level `lean4export` Proof-Spine Compression (`sbir-spine` + Stock `con-ron`)
Interactive scrubber across the passes that actually ran in `compact_big.rs` on the full `1.065B`-expr RH export (plus the local v2.1 benchmark):
- **Pass 1 (Reachability):** Show honestly that `pass1_dead_decls = 0` on the RH export because MIT's export was already cone-pruned (animate cone pruning instead on the local `challenge_simplified.ndjson` slice where `38,521` dead decls were pruned!).
- **Pass 2 (Exact $\alpha$-Canonical Dedup in `compact_big.rs`):** Hash-consing modulo de Bruijn indices (noting hypothesis-permutation quotienting exists only in the small `passes.rs` path, not `compact_big.rs`). Show real top duplicate clusters from `rh_spine_plan.json` (`norm_log_sub_logTaylor_le._simp_1_1`: `5,102 -> 1`, `WeilDeligne.exists_pow_eq_pow_of_deg_eq._simp_1_1`: `4,489 -> 1`, `exists_is_basis_integral._simp_1_2`: `3,426 -> 1`). Total merged in v2: `287,753` thms + `11,184` non-pinned defs.
- **Pass 3 (Proof-Term Normalization):** `5,403,709` rewrites (`mdata`, $\beta$/$\zeta$, `id`, `Eq.symm`/`Eq.trans`/`Eq.refl`).
- **Pass 4 & 5 (Spine Inlining & Hash-Consed NDJSON Emission):**
  - **Honest Magnitude:** In `con-ron`'s hash-consed store, expressions dropped **`1.065B -> 0.997B` (`−6.4%`)**, raw file size dropped **`61.57 GiB -> 53.4 GiB` (`−13.3%`)**, `.zst` dropped **`7.70 GiB -> 6.68 GiB` (`−13.2%`)**, and universe levels in `con-ron` were `22,579` (v1) / `22,740` (v2) vs `21,604` raw (`+5%`). Theorem count dropped `1,246,110 -> 311,022` in v1 (`−75.04%`), primarily by inlining single-use proof terms into their callers rather than erasing information.
  - **Counting Transparency:** Display `con-ron`'s fold-record counts (`524,975` v1 / `594,902` v2) alongside `sbir-spine`'s individual member counts (`541,258` v1 / `611,185` v2), explaining the exact `16,283` delta (`types + ctors + recs - ind_groups`).
  - **Honest Timing Note:** Report single-host `con-ron` check times (`918.0s` v1, `318.3s` v2, both `exit=0`), explicitly noting that single runs on different EC2 hosts without a raw baseline cannot attribute the `918s vs 318s` difference to compression alone.
  - **v2.1 Local Benchmark (`challenge_simplified.ndjson`):** `53,718 -> 10,790` decls (`40,430 -> 5,244` thms, `6.11M -> 990k` exprs) in `3.50s`, stock `con-ron` `exit=0`.

### Act V — Surface `.lean` Compression: Automated Wall vs. Mathematical Rewriting
- **Pareto Tail of `grh-compact` (Measured):** `6,193` theorems (`58,826` theorem lines); Top 500 (`8.07%`) hold **`42.13%` (`24,784` lines)** (top: `ribet_first_order` 155L, `exists_isLaw` 148L, `exists_rep_of_cuspidal_type` 142L).
- **Verified Live Stock Lean `v4.37.0-rc1` Results (Solid Bars):**
  - Chapter merging (`14 -> 5` real `community-rh` modules): `1,007 -> 625` lines (`−37.9%`), `824 -> 532` code lines (`−35.4%`), `63.4 -> 26.8 KB` (`−57.8%`), **`3.12×` faster compile** (`73.6s -> 23.6s`).
  - `grh-compact` staging chapter merge: `796 -> 68` files (`−91.5%`), `1,402 -> 406` imports (`−71.0%`), `7.53 -> 5.80 MB` (`−23.0%`) *(note: `grh_stage12_deep.py` staging was audited via `rh-audit` only, not `lake build`-verified; an adversarial audit found concrete Lean compilation errors in `grh-compact-deep`)*.
  - Automated dead-step + unused-import pruning (`10` fat `community-rh` modules): `−6.0%` lines, `−24.3%` bytes (`107` unused imports pruned); whole-theorem 1-line tactics closed **`0/111`** deep theorems.
  - **Layer-5 Mathematical Proof Rewriting (`10/10` fattest `community-rh` modules — Verified `exit=0` + `Lean.collectAxioms`):** `3,185 -> 2,093` lines (**`−34.3%`**), `2,858 -> 1,892` code lines (**`−33.8%`**), `197.8 -> 127.4 KB` (**`−35.6%`**), `10/10` stock Lean `v4.37.0-rc1` `exit=0` *(caveat: no tool in the repo compares elaborated types; an adversarial audit found a `haveI -> letI` body change in `MatrixRegular.lean`, `public import` deletions in `7/10` modules, `0/10` `.sbih` preservation, and a `2.14×` compile slowdown in `group_b`)*.
- **Projections (Explicitly Dashed & Labeled *"Unverified Engineering Projections"*):** Separate dashed visual band for projected automated scaling (`~45k–55k` code lines), parallel LLM proof-body rewriting (`~35k–48k` code lines), and multi-week cross-chapter refactoring conjecture (`~15k–30k` code lines).

### Act VI — Incremental Build Cutoff & Ambient Blast Radius
- Explains how `Prop` proof irrelevance ($\forall (P : \mathrm{Prop})\,(h _ 1\, h _ 2 : P),\; h _ 1 \equiv h _ 2$) underpins both Lean 4's native `module` system and external content-addressed caching (`tools/sbir-cas/` + `.sbih` digests).
- Interactive 4-module live Lean 4.37 simulator (`CasBase -> CasMid -> CasTop -> CasApp`): proof-body edit keeps `.sbih` identical → `1` rebuilt / `3` skipped (**`3.47×` speedup**, `1,262.85ms`); `baseScale := 3 -> 7` definition edit invalidates transitive `SBIR-EXPORT-v1` closure → `4/4` rebuilt (`4,427.04ms`).
- Clearly labels `sbir-cas bench` (`876 -> 50` rebuilds, `17.52×`) as a **synthetic 1,000-module DAG simulation**.
- Shows `silicon-strict-deps` measured ambient blast radius on `Init`-only `SiliconIR` modules: `142.8×–342.7×` excess loaded constants (`70k–84k` loaded vs `211–492` referenced, which includes the implicit `import Init` prelude; `Expr.getUsedConstants` cannot detect macro/notation/tactic/`@[simp]` elaboration-only imports).

### Act VII — Trust Boundaries: `SBIR v1` Micro-TCB Prototype (Track A, 14 Certs) vs. Stock `con-ron` (Track B, RH)
- Visually splits the screen into **Two Clearly Labeled Trust Panels** (`0` added TCB LoC from all compressors):
  - **Left Panel — Track A (`SBIR v1` Micro-TCB Prototype, 14 Small Benchmark Certs):** 16-byte float-free binary atom layout (big-int limbs, dyadic balls, carry-less $\mathbb{F} _ 2[x]$), Rust `#![no_std]` (`7,848` raw LoC / `7,161` code LoC, `67/67` tests, Miri `0` UB on `sbir-format`), Kani (`3/3` wire/SHA-256 harnesses), C99/CBMC (`12/12` bounded primitive/header harnesses under `-DSBIR_BMC_SMALL_BOUNDS`), Coq (`9/9` `coqchk` closed on 4-step minimal spec), Lean 4.37 (`26/26` on abstract subsets + `Nonempty` witnesses), Rust+C99 full / Python+C++/GPU partial quorum + RX 7900 XTX GPU (`157.2k certs/s`, `0` mismatches).
  - **Right Panel — Track B (Verified the Full RH Export):** Stock unmodified `con-ron --verified --compare` (`exit=0`, `51,692` challenge decls, 5 RH/GRH theorems, `{propext, Classical.choice, Quot.sound}`).

---

## 4. Verified Data Bundle (Measured vs. Synthetic vs. Projected Strictly Tagged)

```json
{
  "track_b_rh_kernel_conron_only": {
    "raw": { "decls": 1484733, "thms": 1246110, "defs": 214241, "levels": 21604, "exprs": 1065214335, "raw_gib": 61.57, "zst_gib": 7.70 },
    "v1":  { "emitted_decls": 541258, "conron_fold_records": 524975, "thms": 311022, "defs": 205902, "conron_levels": 22579, "conron_exprs": 1003965291, "raw_gib": 53.9, "zst_gib": 6.74, "conron_check_s": 918.0, "conron_total_s": 1381, "pass1_dead_decls": 0, "merged_thms": 275554, "rewrites": 5141019 },
    "v2":  { "emitted_decls": 611185, "conron_fold_records": 594902, "thms": 390526, "defs": 196325, "conron_levels": 22740, "conron_exprs": 997195263,  "raw_gib": 53.4, "zst_gib": 6.68, "conron_check_s": 318.3, "conron_total_s": 789,  "pass1_dead_decls": 0, "merged_thms": 287753, "merged_defs": 11184, "rewrites": 5403709 },
    "inductive_count_delta_note": "emitted_decls - conron_fold_records = 16283 (types+ctors+recs vs 1 JSON fold record per inductive group)",
    "v2_1_local_slice": { "initial_decls": 53718, "final_decls": 10790, "initial_thms": 40430, "final_thms": 5244, "initial_exprs": 6112233, "final_exprs": 990084, "elapsed_s": 3.50, "conron_exit": 0 },
    "sbir_spine_tests": "17/17"
  },
  "track_b_surface_lean_verified": {
    "community_rh_workspace_with_mathlib": { "files": 59248, "total_lines": 14329427, "code_lines": 12474203 },
    "grh_compact_rh_only": { "files": 796, "total_lines": 112854, "code_lines": 76166, "bytes": 7533866, "thms": 6193, "thm_lines": 58826, "top500_thm_lines": 24784, "top500_pct": 42.13 },
    "grh_compact_stage12_staging_unbuilt": { "files": 68, "total_lines": 90793, "code_lines": 75243, "bytes": 5804230, "imports_before": 1402, "imports_after": 406, "lake_build_verified": false },
    "live_14mod_chapter_merge": { "files": [14, 5], "lines": [1007, 625], "code_lines": [824, 532], "bytes": [63442, 26751], "compile_ms": [73576.1, 23562.5], "lean_exit": 0 },
    "live_10mod_automated": { "lines": [3185, 2993], "code_lines": [2858, 2738], "bytes": [197823, 149811], "pruned_imports": 107, "whole_thm_1liners": "0/111", "lean_exit": 0 },
    "live_10mod_layer5_rewrite": { "lines": [3185, 2093], "code_lines": [2858, 1892], "bytes": [197823, 127361], "lean_exit": 0, "caveats": "no elaborated-type comparator; MatrixRegular.lean haveI->letI; 7/10 public import deletions; 0/10 .sbih preserved; group_b 2.14x slower" }
  },
  "unverified_projections_conjecture": {
    "automated_grh_compact_code_lines": [45000, 55000],
    "parallel_llm_body_rewrite_code_lines": [35000, 48000],
    "cross_chapter_refactor_conjecture_code_lines": [15000, 30000]
  },
  "early_cutoff_and_synthetic": {
    "sbir_cas_tests": "13/13",
    "live_4mod_lean437": { "proof_edit_ms": 1262.851, "speedup": "3.47x", "rebuilt": 1, "skipped": 3, "type_def_edit_rebuilt": 4, "type_def_edit_ms": 4427.036 },
    "synthetic_1000mod_dag_simulation": { "naive_rebuilds": 876, "early_cutoff_rebuilds": 50, "speedup": "17.52x", "planner_ms": 4.77 },
    "strict_deps_blast_radius_incl_init": "142.8x–342.7x"
  },
  "track_a_sbir_v1_prototype_14_certs": {
    "rust_tcb_raw_loc": 7848, "rust_tcb_code_loc": 7161, "rust_tcb_tests": 67, "lean_theorems_abstract_subset": 26, "coq_closed_4step_spec": 9, "cbmc_bounded_harnesses": 12, "kani_wire_harnesses": 3, "gpu_certs_per_sec": 157200.3, "arena_prescreen_tests": "20/20"
  }
}
```

---

## 5. Claude Artifact Engineering Architecture & Copy-Paste Prompt

- Single-file React component (`RHProofCompression.jsx`) using ONLY `react`, `lucide-react`, and Tailwind CSS, with DPR-scaled HTML5 `<canvas>` DAG animations and pure `<svg>` diagrams.
- **Prompt to paste after Sections 1–4:**
  *"Build this as a single-file interactive React Claude Artifact (`RHProofCompression.jsx`) using only `react`, `lucide-react`, and Tailwind CSS with 60fps HTML5 Canvas DAG motion graphics and animated SVG diagrams. Follow all 7 acts, the 'Blackboard Meets Silicon Die' aesthetic, Cinematic Auto-Play + scrubbers, and the Mathematician/Systems lens toggle. Strictly enforce Track A (`SBIR v1` micro-TCB prototype on 14 small certs) vs. Track B (`lean4export` + `con-ron` on RH) separation, cite prior art accurately, label synthetic benchmarks and unverified projections explicitly, and embed ONLY the numbers from Section 4."*
