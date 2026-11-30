# Layer 2 Automated Proof Compression (`silicon-hammer-shrink`)

This document specifies and verifies **Layer 2 (`silicon-hammer-shrink`)** of the `lean-silicon-ir` Lean 4.37 compaction stack, using only live measurements from `bench/run_hammer_bench.py` (`spine_bench/hammer_e2e_results.json`), `lean/SiliconIR/Pipeline/HammerShrink.lean`, `spine_bench/hammer_shrink_report.json`, and `spine_bench/level_soundness_shrink_report.json`.

---

## 1. Architecture: Deterministic Bounded-Heartbeat Hammer Cascade

`silicon-hammer-shrink` (`lean/SiliconHammerShrink.lean` $\to$ `lean/SiliconIR/Pipeline/HammerShrink.lean`) operates directly on a compiled Lean 4.37 module (`Lean.importModules`) and its `.lean` source file without modifying the Trusted Computing Base (**0 added TCB LoC**).

### 1.1 Per-Theorem Pipeline

1. **Source & Environment Matching:**
   - Parses top-level `theorem` declaration spans (`start_line .. end_line` and proof body `valStartPos .. valEndPos`) from the `.lean` source using Lean 4.37's `Lean.Parser.parseHeader` / `parseCommand`.
   - Matches each user-written theorem to its exact elaborated `TheoremVal` in the compiled `Environment` (skipping internal auto-generated `._proof_*` / `._simp_*` helpers).
2. **Deterministic 1-Line Hammer Cascade (`maxHeartbeats := 50000`):**
   - Evaluates candidate 1-line tactics in fixed deterministic order (fastest and cleanest first):
     1. `rfl`
     2. `trivial`
     3. `omega`
     4. `simp`
     5. `grind`
     6. `simp_all`
     7. `intros; rfl`
     8. `intros; omega`
     9. `intros; simp`
     10. `intros; grind`
     11. `decide`
   - Each candidate `by <tactic>` is elaborated inside `Meta.forallTelescope tv.type` (preserving `tv.levelParams`) with `errToSorry := false` and a strict `maxHeartbeats := 50000` budget so slow tactics abort in milliseconds.
3. **Kernel Check + `PolicyGate` Axiom Audit:**
   - Rejects any candidate with elaboration errors or unassigned metavariables (`val.hasExprMVar || val.hasLevelMVar`).
   - Checks the synthesized proof term directly with the Lean 4.37 kernel via `Lean.addDecl` on a scratch `Environment`.
   - Collects all transitive axioms via `Lean.collectAxioms` and enforces `SiliconIR.Lower.PolicyGate` (`isForbiddenAxiomName` / `standardAxioms`), guaranteeing **zero** `sorryAx`, **zero** `ofReduceBool`, **zero** `native_decide`, and **zero** `trustCompiler`.
4. **Strict `min(hammer, term, tactic)` Selection:**
   - Computes the line count of replacing the proof body with `:= by <winning_tactic>`.
   - Applies the replacement **only** if it strictly reduces the theorem's line count (`shrunk_lines < original_lines`); otherwise preserves the original proof verbatim (`kept_original`), ensuring `lines(after) <= lines(before)` for every declaration (including deep inductive proofs).

---

## 2. Live End-to-End Verification Results (`bench/run_hammer_bench.py`)

All measurements below were produced by running `python bench/run_hammer_bench.py` (`spine_bench/hammer_e2e_results.json`, `all_passed: true`) on `SiliconIR.Examples.HammerSlopDemo` and `SiliconIR.Verify.LevelSoundness`.

### 2.1 Before vs. After Source Metrics & Compile Times

| Target Module | Metric | Before | After (`*Shrunk.lean`) | Delta |
|---|---|---:|---:|---|
| **`SiliconIR.Examples.HammerSlopDemo`** | Total lines | `403` | **`190`** | **`-213` (`-52.85%`)** |
| | Non-blank lines | `354` | **`141`** | **`-213` (`-60.17%`)** |
| | File bytes | `11,236` B | **`6,284` B** | **`-4,952` B (`-44.07%`)** |
| | Stock `lake env lean` time | `1,005.48` ms | **`968.61` ms** | `-36.87` ms (`exit=0`) |
| | `silicon-hammer-shrink` wall time | — | `1,361.36` ms | — |
| | Theorems shrunk / total | — | **`29 / 35`** | `6` kept (incl. 3 deep inductive) |
| **`SiliconIR.Verify.LevelSoundness`** | Total lines | `541` | **`538`** | **`-3` (`-0.55%`)** |
| | Non-blank lines | `495` | **`492`** | **`-3` (`-0.61%`)** |
| | File bytes | `18,872` B | **`18,842` B** | **`-30` B (`-0.16%`)** |
| | Stock `lake env lean` time | `1,696.96` ms | `1,713.28` ms | `+16.32` ms (`exit=0`) |
| | `silicon-hammer-shrink` wall time | — | `1,271.86` ms | — |
| | Theorems shrunk / total | — | **`3 / 21`** | `18` kept (deep structural proofs) |

*Note on `HammerSlopDemo.lean` line accounting:* `hammer_shrink_report.json` records `404 -> 191` (`-213` lines, `52.7%`) counting the trailing newline slot, while Python `splitlines()` records `403 -> 190` (`-213` lines, `-52.85%`); both measure the exact same **`213`-line reduction**.

### 2.2 Per-Tactic Win Distribution

| Winning 1-Line Tactic | `HammerSlopDemo` Wins | `LevelSoundness` Wins |
|---|---:|---:|
| `omega` | `11` | `0` |
| `rfl` | `6` | `3` |
| `simp` | `6` | `0` |
| `grind` | `5` | `0` |
| `trivial` | `1` | `0` |
| `kept_original` | `6` | `18` |
| **Total theorems** | **`35`** | **`21`** |

In `HammerSlopDemo.lean`, all three genuinely deep inductive proofs (`sumUpTo_closed_form`, `binTree_mirror_mirror`, `binTree_size_mirror`) were automatically preserved (`kept_original`), while bloated multi-line `have`/`calc`/`rw`/`with_unfolding_all` proofs collapsed to 1-line tactics. In `LevelSoundness.lean`, `18` deep structural inductions were preserved and `3` trivial lemmas (`imax_zero_right`, `imax_succ_succ`, `imax_imax_zero`) collapsed to `by rfl`.

### 2.3 Three Independent Verification Checks

| Verification Check | `HammerSlopShrunk.lean` | `LevelSoundnessShrunk.lean` |
|---|---|---|
| **1. Stock Lean 4.37 (`lake env lean`)** | **PASS** (`exit=0`, `968.61` ms) | **PASS** (`exit=0`, `1,713.28` ms) |
| **2. Axiom & Policy Audit (`#print axioms`)** | **PASS** (`35/35` parsed, `978.34` ms)<br>Axioms: `[Classical.choice, Quot.sound, propext]`<br>Forbidden (`sorryAx`, `ofReduceBool`, `native_decide`, `trustCompiler`): **`0`** | **PASS** (`21/21` parsed, `1,745.34` ms)<br>Axioms: `[Classical.choice, Quot.sound, propext]`<br>Forbidden (`sorryAx`, `ofReduceBool`, `native_decide`, `trustCompiler`): **`0`** |
| **3. Definitional Type-Identity Audit (`Meta.isDefEq`)** | **PASS** (`TYPE_AUDIT_OK 35`, `3,135.16` ms)<br>`levelParams ==` and `Meta.isDefEq` verified for all `35/35` theorems | **PASS** (`TYPE_AUDIT_OK 21`, `3,662.82` ms)<br>`levelParams ==` and `Meta.isDefEq` verified for all `21/21` theorems |

---

## 3. The Full 5-Layer Lean Compaction Ladder (0 Added TCB LoC)

Combining Phases 7, 9, 11, and 12 yields a complete, kernel-checked 5-layer compaction pipeline with **zero additions to the Trusted Computing Base**:

| Layer | Phase & Tool | Mechanism | Output / Guarantee |
|---|---|---|---|
| **Layer 0** | **Phase 7** (`.sbih` / `.sbprof` + `merge_train.py`) | Offline hint & elaboration-profile mining from `.sbprof` / `.sbih` caches to guide tactic/inlining budgets | Learned, deterministic cost models; zero runtime trust |
| **Layer 1** | **Phase 9** (`tools/sbir-spine` Pass 1–5) | Kernel-level NDJSON/`.sbir` spine collapse: root-cone tree-shake, alpha + hypothesis-permutation dedup, `mdata`/zeta/beta/`id`/`Eq` normalization, fixed-point single-use & glue inlining, bottom-up `let`-CSE | Minimal `.sbir` / NDJSON kernel spine verified by stock `sbir-cli` & `con-ron` |
| **Layer 2** | **Phase 12** (`silicon-hammer-shrink`) | Deterministic bounded-heartbeat (`50000`) Lean 4.37 hammer cascade (`rfl`, `trivial`, `omega`, `simp`, `grind`, `simp_all`, `intros; ...`, `decide`) gated by `Lean.addDecl` + `PolicyGate` | Replaces verbose multi-line tactic slop with 1-line kernel-verified proofs |
| **Layer 3** | **Phase 11** (`sbir-spine hybrid-shrink`) | Per-declaration `min(hammer_tactic_block, sbir_to_lean_term_proof)` selector using the Layer 1 kernel oracle | Strictly achieves `lines <= min(lines(hammer_tactic), lines(pure_term))` |
| **Layer 4** | **Phase 11 & 12** (`sbir-spine rh-audit` + `bench/run_hammer_bench.py`) | Read-only repo-wide line/redundancy auditing + 3-gate stock Lean 4.37 CI (`lake env lean`, `#print axioms`, `Meta.isDefEq` type-identity) | End-to-end machine-checked receipts with **0 added TCB LoC** |
