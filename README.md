# `sbir`

[![CI](https://github.com/DevinWatson/sbir/actions/workflows/ci.yml/badge.svg)](https://github.com/DevinWatson/sbir/actions/workflows/ci.yml)

A clean-room, layered proof-engineering and verification prototype for Lean 4 (`v4.37.0-rc1`).

> **Status (2026-11-28, Phase 20):** this is a clean-room proof-engineering and verification prototype. Every gate and verified subset is stated explicitly below (and in [Known limitations](#known-limitations)).
>
> **Phase 20 upgrades (local multi-model execution, 0 added TCB LoC from untrusted tools):**
> - **Track A (`tools/sbir-spine/` v3):** ported hypothesis-permutation theorem quotienting (Pass 2B), deep normalization (`Eq.rec`/`congrArg`/`Function.comp`/`Prod.fst/snd`/`Proj`, Pass 3B/3C), binder-name-insensitive alpha hash-consing, smart root-guarded monomorphic inlining (Pass 5C), and `--all-roots` (`21/21` tests, `0` Clippy warnings; full 53,718-decl slice `7,442,599 -> 7,177,175` exprs `−3.57%` / `405.3 MB -> 391.2 MB` `−3.49%`; stock `con-ron --verified` `exit 0` on both structurally valid twins).
> - **Track B (`checker/sbir-cli` `--arena`):** added context-aware `infer_type`/`whnf`/`def_eq` caches and independent single-motive recursor reconstruction (`54/54` Arena tests PASS, `76/76` checker workspace tests PASS, `0` Clippy warnings); accepts real Lean 4 RH export `ai_slop.ndjson` (`352` decls, `exit 0` in `1.89 s`) and independently verifies the first `268` real `Init` declarations of `challenge_rooted.ndjson` / `compact_rooted_v2.ndjson` and supports mutual & nested inductives (`Lean.Syntax` / `Array Lean.Syntax`), `Acc.rec` subsingleton elimination, `--enable-str-lit` string literals, `lean4#14576` & `lean4#16730` projection guards, `verify-lrat` RUP/RAT checking, and Lean 4.37 `Std.HashMap.insert` (`2,241` declarations).
> - **Track C (strict Layer-5 RH `.lean` compression + cross-file miner):** added `scripts/mine_duplicate_lemmas.py` (scanned `2,159` built-`.olean` RH files / `21,951` theorem/lemma decls -> `66` cross-file duplicate clusters) and scaled `scripts/verify_layer5_strict.py` to **`60/60` disjoint `STRICT_PASS` modules** (`282` kernel-checked public decls, lines `9,586 -> 7,040` `−26.56%`, code lines `8,647 -> 6,356` `−26.49%`, bytes `558,072 -> 433,417` `−22.34%`, `0` mismatches, `0` warnings).
> - **Track D (`tools/sbir-spine-stream/`):** brand-new standalone `#![forbid(unsafe_code)]`, zero-external-crate Rust 1.85 out-of-core streaming compactor + lossless binary `.sbirpack` archive (`12/12` tests, `0` Clippy warnings; `3.14×` binary archive reduction with byte-for-byte NDJSON roundtrip; `5,000,000`-line prefix scan on the `61.57 GiB` `solution.ndjson.zst` at **`63.30 MiB` peak compactor RSS** / `52,730 lines/s`; stock `con-ron --verified` `exit 0` on valid `289`-decl and `1,812`-decl slices).

`lean-silicon-ir` follows the **de Bruijn criterion**: untrusted tools may search and transform freely, and a separate checker re-checks the output. It has two tracks:

- **Track A — `SBIR v1` certificate format and checkers (`checker/`, `ref-checker/`, `lean/`, `formal/rocq/`):** a float-free binary certificate format with exact integer, bit-string and dyadic-ball evaluation.
  - The Rust checker is the reference implementation, with a C99 port.
  - A partial Python checker and a host C++ / GPU checker cover subsets.
  - Lean and Coq proofs cover small separate models of the rule set, not the checker code.
  - All results are on a 14-certificate test suite. *(Not wired to `lean4export`; see the arena note above.)*
- **Track B — untrusted proof compression and incremental-build tooling (`tools/`, `scripts/`, `0` added TCB LoC):**
  - proof-spine compression (`sbir-spine`) for `lean4export` v3.1+ NDJSON, whose outputs are re-checked by stock [`con-ron`](https://github.com/leanprover/con-ron);
  - `.sbih` early-cutoff tooling (`sbir-cas`, `silicon_build.py`);
  - import auditing (`silicon-strict-deps`);
  - surface `.lean` compression workflows checked by stock Lean `v4.37.0-rc1`.

---

## Architecture

1. **Layers 0 and 1 — untrusted frontend, optimizers and build orchestration (`0` added TCB LoC):**
   - Lean 4 elaboration, tactics and the untrusted tools: `tools/sbir-opt`, `tools/sbir-spine`, `tools/sbir-cas`, `lean/SiliconPipeline.lean`, `lean/SiliconStrictDeps.lean`, `lean/SiliconHammerShrink.lean` and `scripts/`.
   - They may search, merge, cache and optimize, but they certify nothing; a checker must re-check every output.
2. **Layer 2 — binary trust boundary (`.sbir` v1 core and `.sbview` sidecar):**
   - The format is 16-byte-aligned flat binary sections holding:
     - bit strings, with carry-less `CLMUL`;
     - little-endian limbed integers;
     - exact dyadic balls `(m, mExp, err, errExp)`;
     - SHA-256 digests;
     - explicit typing, conversion and VM steps.
   - The format and checkers contain no floating-point types. Budget and overflow limits give `INCONCLUSIVE (2)`.
   - Human metadata is stripped into an untrusted `.sbview` sidecar outside the core Merkle root. As a result, alpha-identical proofs produce identical `.sbir` bytes.
   - `PolicyGate` (in the Lean lowering) rejects `sorryAx`, `Lean.ofReduceBool`, `_native.native_decide.ax_*`, `Lean.trustCompiler`, `unsafe`/`partial` and `@[implemented_by]`.
3. **Layer 3 — checkers (`checker/`, `ref-checker/`, `quorum/`):**
   - **Rust checker** (`sbir-format` + `sbir-core` + `sbir-inductive`, `8,237` raw LoC / `7,560` non-blank/non-comment LoC, excluding `#[cfg(kani)]` harnesses): `#![no_std]`, `#![forbid(unsafe_code)]`, no external crates. Reference implementation of `spec/RULE_TABLE_v1.md` (`v1`) and the core `spec/SBIR_v2_SPEC.md` Mathlib-completeness extension (`v2`, strictly version-gated).
   - **ISO C99 port** (`checker/sbir-c99/`): builds with GCC and Clang under `-std=c99 -pedantic -Wall -Wextra -Werror`, with UBSan and ASan. In about 3,200 mutated certificates it never accepted one that Rust rejected, or the reverse.
   - **Python reference** (`ref-checker/sbir_ref.py`), **partial**:
     - It implements the header, section, Merkle and record checks, the `E_EVAL`, `C_EVAL` and `C_REFL` rules, and a VM-opcode subset.
     - Any other rule or opcode gives `INCONCLUSIVE`, never `ACCEPT`.
     - Before 2026-11-27 it silently ignored the rules it did not implement, and it accepted 11 out of 11 certificates carrying one bogus step.
     - It was written by the same author from the same spec as the Rust code, so it is not an independent design.
   - **GPU / host C++ kernel** (`checker/sbir-gpu/kernels/sbir_gpu_core.h`), integer-only:
     - **Partial**, like the Python reference. It runs the full header, section, Merkle and record validation ported from the Rust parser, and fully checks `E_EVAL`, `C_EVAL`, `C_REFL` and `W_NAT_OP`.
     - It returns `INCONCLUSIVE` (code 103, `NOT_CHECKED`) for the typing, `S_INST`/`S_LEVEL_INST`, `T_PROJ_PROOF`, `W_IOTA_IDX` and `D_DECL` steps, which it checks only for shape.
     - The HIP and CUDA runners validate each buffer on the host before uploading it, so invalid input never reaches the device.
     - Before 2026-11-27 it accepted those steps after index-bounds checks alone, and it segfaulted on a crafted certificate with a valid hash.
   - **`sbir-cli --arena`**, a `#![forbid(unsafe_code)]`, zero-external-crate Lean 4 `lean4export` NDJSON CIC kernel checker (`arena_kernel.rs` + `arena_ndjson.rs`): exit `0` (`ACCEPT`) when all declarations type-check inside the verified fragment (universe `IMax` engine, bidirectional CIC `infer_type`, `whnf` + lazy height-ordered `def_eq` with proof irrelevance and function/structure eta, non-mutual inductives with positivity/universe/large-elim checks, quotients, standard axioms `{propext, Classical.choice, Quot.sound}`), exit `1` (`REJECT`) on definite structural/typing/inductive/banned-axiom errors, and exit `2` (`DECLINE`, fail-closed) on unsupported features, custom axioms, or fuel exhaustion. See [arena/README.md](arena/README.md).

---

## Verification status

### Track A — what each gate establishes

The scope is the 14-certificate `SBIR v1` test suite. The run logs are in [docs/FORMAL_VERIFICATION_RECEIPTS.md](docs/FORMAL_VERIFICATION_RECEIPTS.md) and [docs/HARDENING_AND_VERIFICATION.md](docs/HARDENING_AND_VERIFICATION.md).

| Gate | What it establishes | Location |
|---|---|---|
| **Rust tests** | `76/76` pass (`3` in `sbir-format`, `70` in `sbir-mutants` covering paradox, soundness, builtin, wire, all 7 P0 exploit classes, and 7 `SBIR v2` positive/adversarial suites, `3` in `sbir-cli` for `Sort u` inductives and cache/fuel safety). Miri reports no UB on `sbir-format`. `cargo clippy --workspace --all-targets -- -D warnings` is clean on Rust 1.85 and Rust 1.100. CI pins 1.85. | `checker/` |
| **Lean 4.37 (`Init` only)** | 27 audited theorems use only `{propext, Classical.choice, Quot.sound}` (`AxiomAudit.lean` + `Verify.lean`). They cover separate abstract models, not the Rust or C code: `SbirSoundness.lean` now includes `T_CONV` and `W_BETA` (`defEq_sound`, `checkTrace_sound`, `checkTrace_consistent`, `consistency`, `sbirCtxOk_nonempty`); `EvalVM/Soundness.lean` proves bytecode stack-VM soundness (`DyExpr.compile_evalVM`, `DyExpr.evalVM_compile_sound`) and `CertGoal.check_sound`; `BigNatSoundness.lean` covers core add/mul/divmod/shift primitives (plus `clmul 0 b = 0` / `clmul a 0 = 0`). | `lean/SiliconIR/Verify/`, `lean/SiliconIR/EvalVM/Soundness.lean`, `lean/SiliconIR/AxiomAudit.lean` |
| **Coq 8.18.0** | `coqc` and `coqchk` pass with 0 axioms and 0 `Admitted` (`Print Assumptions` closed on `checkTrace_sound`, `checkTrace_consistent`, `validTrace_sound`, `consistency`, `sbirCtxOk_nonempty`). Covers an abstract `SBIR` core model with executable `checkTrace`, `term_eqb` level checks, `T_CONV`/`W_BETA` `DefEq`, and `Nonempty` model witness (separate from the Rust/C99 code). | `formal/rocq/SBIR_v1.v` |
| **CBMC (C99)** | `14/14` bounded harnesses in `checker/sbir-c99/run_cbmc.sh` pass with `--unwinding-assertions` under `-DSBIR_BMC_SMALL_BOUNDS` (`4096 -> 8`, `512 -> 8`), including symbolic header/buffer checks (`harness_header_parse`, `harness_check_buffer_symbolic`), `uint64_t` bitstring word-count overflow (`harness_bitstring_word_overflow`), BigNat, Dyadic, and Level harnesses. | `checker/sbir-c99/cbmc_harness.c` |
| **Kani (Rust)** | `6/6` harnesses on `sbir-format` (blocking CI job, `7m 04s` total, `2.54 GB` peak RSS under GitHub's 7 GB Ubuntu runner): `kani_header_parse_panic_free`, `kani_parse_structural_truncated_panic_free`, `kani_parse_structural_symbolic_sec0_bounds_panic_free` (symbolic sec0 bounds/alignment/overflow), `kani_sha256_panic_free` (concrete 64-byte block), `kani_verify_merkle_section0_mismatch_panic_free` (concrete `decl_digest` Leaf 0 + mismatched sec0 digest), and `kani_validate_internals_symbolic_level_record` (exhaustive over all `2^128` 16-byte level records). Does not cover `sbir-core` or `sbir-inductive`. | `checker/sbir-format/src/kani_proofs.rs` |
| **Quorum & GPU** | Rust and C99 (`gcc`/`clang`) check full typing/conversion steps and agree on all 14 certificates. Python and the host C++/HIP GPU core are partial evaluators covering `E_EVAL`/`C_EVAL`/`C_REFL`/`W_NAT_OP`, returning `INCONCLUSIVE` on typing steps. `sbir_quorum.py` counts `c99_micro_gcc` + `c99_micro_clang` as 1 codebase family (`c99_micro`) for `--min-quorum` and rejects unanimous `INCONCLUSIVE`. Post-hardening live RX 7900 XTX HIP run: `13/13` quorum receipts re-certified with `--with-hip-gpu` (`0` disagreements) and `10,000` certificates checked in `71.979 ms` (`138,928.8 certs/s`, `2.38×` vs 1T CPU, `cpu_gpu_mismatches = 0`). | `quorum/sbir_quorum.py`, `receipts/`, `bench/results_rx7900xtx.json` |
| **Receipts** | Schema v2 (2026-11-27). The 14 inputs ship in `receipts/inputs/`. `verify-receipt` checks each input's SHA-256 and **re-runs every recorded CPU checker** available locally, failing on any changed verdict, unanimous `INCONCLUSIVE`, or fewer agreeing implementation families than `min_quorum`. `receipt_sha256` is an unkeyed integrity checksum, not a signature. `--integrity-only` skips re-execution. The GPU is not re-run by `verify-receipt`. | `receipts/`, `quorum/sbir_quorum.py` |
| **Differential fuzzer** | `fuzz/diff_fuzz.py --seed 42 --cases 1000` compares Rust, C99, C++ host, and Python. Python declining a rule it does not implement is not counted as a mismatch, and any C99/C++ crash or verdict split fails (`exit 1`). `rehash_sbir` hashes Merkle Leaf 0 (including `decl_digest`) matching the spec. | `fuzz/diff_fuzz.py` |
| **Dyadic arithmetic** | 1,000 random programs (`+ − ×`, `<`, `≤`, positivity), each claimed true, were checked against an exact rational range oracle. There were 0 false accepts in Rust, C99 or Python. | (review scripts, not in repo) |
| **Arena kernel** | `54/54` tests in `arena/tests/` (`10 accept_* -> 0`, `25 invalid_* -> 1`, `4 decline_* -> 2`). Accepts real Lean 4 exports `propIdA.ndjson` and `ai_slop.ndjson` (`352` decls, `exit 0` in `1.89 s`), verifies the first `268` real `Init` declarations of `challenge_rooted.ndjson` / `compact_rooted_v2.ndjson`, and fails closed (`exit 2`) at decl `269` (`Lean.Syntax`, nested inductive `Array Lean.Syntax`). | `arena/`, `checker/sbir-cli/src/arena_kernel.rs` |

### Track B — Proof Compression & Incremental Build Tooling (`0` Added TCB LoC)

**Reproducibility caveat for every `con-ron` figure below:**

- The `con-ron` logs, the SHA-256 of the input export, and the `con-ron` commit used are **not** in this repository. `aws/run_rh_spine_aws.sh` clones `con-ron` at HEAD.
- So the `exit=0` results cannot be reproduced from the repo alone.
- The protection of the headline statements comes from `con-ron --compare` against the independent challenge file, not from `sbir-spine`. `sbir-spine` itself does not compare statements or axiom sets.

#### 1. `tools/sbir-spine/` (`lean4export` NDJSON compression, checked by stock `con-ron`)

The input was the full upstream `community-rh` / GRH `lean4export` NDJSON:

- `1,484,733` declarations: `1,246,110` theorems and `214,241` definitions;
- `1,065,214,335` expressions;
- `61.57 GiB` raw, `7.70 GiB` as `.zst`;
- already root-cone pruned, so `pass1_dead_decls = 0`.

Results:

- **v1 (`rh-full`):**
  - `541,258` declarations emitted. `con-ron` counts `524,975` fold records; the `16,283` difference is because an inductive group is one JSON fold record but several declarations (types, ctors, recs).
  - `311,022` theorems remain (`−75.04%`), mainly through single-use inlining and `275,554` merges of α-duplicate theorems.
  - `1,009,084,797` expressions exported (`1,003,965,291` as counted by `con-ron`), `53.9 GiB` raw, `6.74 GiB` `.zst`.
  - Reported `exit=0` from stock `con-ron --jobs=16 --verified --compare` (`918.0 s` check, `1,381 s` total).
- **v2 (`rh-full-v2`):**
  - Added deduplication of non-pinned `Def`s: `11,184` merged, `214,241 → 196,325` definitions.
  - Added post-inline rewrite and dedup cleanup: `5,403,709` rewrites, `287,753` merged theorems.
  - `999,954,271` expressions exported, or `997,195,263` as counted by `con-ron`. That is `−6.4%` against the raw export's `sbir-spine` count. The two counts come from different counters; on one counter the reduction is about `−6%`.
  - `53.4 GiB` raw (`−13.3%`), `6.68 GiB` `.zst`.
  - Reported `exit=0` from stock `con-ron`: `594,902` fold records, `318.3 s` check, `789 s` total, on a different host from v1, with no raw `con-ron` baseline.
- **v2.1 (`compact_big.rs`):**
  - Added bounded early-exit `expr_dag_size_bounded` and a two-phase Pass 4, which drains single-use chains before multi-use inlining.
  - On the `53,718`-declaration `challenge_simplified.ndjson` slice: `53,718 → 10,790` declarations, `40,430 → 5,244` theorems, `6,112,233 → 990,084` expressions, in `3.50 s`.
  - Reported `con-ron --verified` `exit=0`.
- **v3 (`tools/sbir-spine/`, `21/21` tests, `0` Clippy warnings):**
  - Added Pass 2B hypothesis-permutation quotienting (`90` permuted theorems merged on the full `53,718`-decl slice), Pass 3B/3C deep normalization (`Eq.rec`/`ndrec`/`recOn`/`ndrecOn` on `Eq.refl`, `congrArg` on `Eq.refl`, `Function.comp`, `Prod.fst/snd (Prod.mk)`, `Proj` on ctor args: `4,473` firings), binder-name-insensitive Pass 5 alpha hash-consing, Pass 5C root-guarded monomorphic inlining (`205,782` exprs saved vs unguarded root inlining), and `--all-roots`.
  - Full `53,718`-decl slice (`--all-roots`): `7,442,599 → 7,177,175` exprs (`−3.57%`), `405.3 MB → 391.2 MB` (`−3.49%`, first config below raw bytes). Verified `con-ron --verified` `exit=0` on both structurally valid twins (`challenge_fixed.ndjson`: `9,482` decls; `challenge_simplified.ndjson`: `9,603` decls / `971,484` exprs).
- **Out-of-core streaming compactor (`tools/sbir-spine-stream/`, `12/12` tests, `0` Clippy warnings):**
  - Standalone `#![forbid(unsafe_code)]`, zero-external-crate Rust 1.85 disk-backed compactor (`<= 16 GB` configurable RAM budget) with lossless 16-byte-aligned binary `.sbirpack` archive (`395.5 MB → 126.1 MB`, `3.14×` smaller, SHA-256 byte-for-byte NDJSON roundtrip).
  - Verified `con-ron --verified` `exit=0` on a valid `289`-decl prefix (`152.12 MiB` RSS) and an independent `100,000`-line / `1,812`-decl slice of `solution.ndjson.zst` (`47.43 MiB` RSS).
  - `5,000,000`-line streaming prefix scan on the `61.57 GiB` `solution.ndjson.zst`: `52,730 lines/s`, **`63.30 MiB` peak compactor RSS** (`63.09 MiB` final-quarter median; `334.22 MiB` sampled tree peak incl. zstd decoder).

#### 2. Incremental compilation (`RFC-005`, `tools/sbir-cas/`, `lean/SiliconStrictDeps.lean`)

These tools add external SHA-256 content-addressed caching to Lean 4's module system, using a `.sbih` interface hash.

**Known limitations of `.sbih`:**

- It is a lexical token hash computed without elaboration. While the `#` infinite loop, `}}` double-delimiter depth desync, `where` aux clauses, `public`/`meta`/`module`/`include`/`omit`/`run_cmd` starters, and `match |` inside theorem types have been fixed in `sbir-cas` (`13/13` tests), an unelaborated lexical hash cannot capture all Lean 4 syntactic or macro-expanded interface changes, and Mathlib or manifest changes do not invalidate the cache.
- Downstream action keys now include `module_name` and the transitive exported closure hash (`SBIR-EXPORT-v1`). Treat the cache as an optimisation that needs a full rebuild before release.

- **`tools/sbir-cas/`** (`13/13` tests pass): in a synthetic simulation with 1,000 modules and 2,800 edges (`sbir-cas bench --modules 1000 --edits 50`):
  - 50 proof-body edits caused `50` rebuilds instead of `876` (`17.52×`);
  - 50 signature edits caused `190` rebuilds instead of `876` (`4.61×`).
- **`scripts/silicon_build.py`** (stock Lean `v4.37.0-rc1`), on a 4-module chain (`CasBase → CasMid → CasTop → CasApp`):
  - a proof-body edit left the `.sbih` unchanged, rebuilding 1 module and skipping 3 (`3.47×` speedup, `1,262.85 ms`);
  - a `baseScale := 3 -> 7` definition edit invalidated the transitive `SBIR-EXPORT-v1` closure and rebuilt all `4/4` modules (`4,427.04 ms`).
- **`lean/SiliconStrictDeps.lean`** (`lake build silicon-strict-deps`): compares `Expr.getUsedConstants` with the declared imports. It measured `70k–84k` constants loaded against `211–492` referenced (`142.8×–342.7×`), which includes the implicit `import Init` prelude (~70k constants). `Expr.getUsedConstants` cannot detect elaboration-only imports (macros, notations, tactics, `@[simp]`).

#### 3. Surface `.lean` source compression (`scripts/grh_stage12_deep.py`, `scripts/premise_hammer_shrink.py`, `scripts/pareto_proof_minimizer.py`)

- **Upstream sizes:**
  - The full `community-rh` workspace is `14,329,427` lines across `59,248` files, including vendored Mathlib, Batteries and Aesop.
  - The RH-specific `grh-compact` repo is `112,854` lines (`76,166` code lines across `796` files, `6,193` theorems).
- **Chapter merging and header consolidation:**
  - `grh-compact` staging went from `796 → 68` files, `1,402 → 406` import lines, and `7.53 MB → 5.80 MB`.
  - On `14 → 5` merged `community-rh` chapters, stock Lean showed:
    - lines `1,007 → 625`;
    - code lines `824 → 532`;
    - bytes `63.4 KB → 26.8 KB`;
    - compile time `73.6 s → 23.6 s`.
  - All `5/5` chapters gave `exit=0`, with standard axioms only.
- **Automated pruning and proof rewriting:**
  - Unused-import pruning (`107` imports across `10` `community-rh` modules) plus dead-step cleanup cut `24.3%–30.9%` of bytes and `6.0%–9.5%` of lines. All `24/24` runs gave `exit=0`.
  - Replacing whole proofs with 1-line tactics closed `0/111` theorems.
  - Compiler-gated proof rewriting across the same `10` modules cut lines `3,185 → 2,093`, code lines `2,858 → 1,892` and bytes `197.8 KB → 127.4 KB`.
  - Each rewritten module gave `exit=0` under stock Lean, with `{propext, Classical.choice, Quot.sound}` only.
  - **Strict Kernel-Equivalence Verification (`scripts/verify_layer5_strict.py`, Phases 18–20):** Built a strict Lean 4.37 meta probe that imports original `.olean`s and compares every public declaration across all namespaces (`ConstantInfo` kind, `levelParams`, `Meta.isDefEq` + structural `Expr` equality on `type`, structural `Expr` equality on `defnInfo.value` catching `haveI -> letI`, `@[simp]`/`instance`/`protected` attributes, exact `public import` preservation, `0` unused-tactic warnings, `{propext, Classical.choice, Quot.sound}` only). Repaired all earlier audit findings (`group_a`/`group_b`) and scaled across `batch2`–`batch6` (60 disjoint built-`.olean` `community-rh` modules total):
    - **60/60 STRICT PASS** (`282` public declarations checked, `0` mismatches, `0` forbidden tokens, `0` unused-tactic warnings, `100%` `public import` preservation);
    - Lines `9,586 → 7,040` (`−26.56%`), code lines `8,647 → 6,356` (`−26.49%`), bytes `558,072 → 433,417` (`−22.34%`).
    - Cross-file duplicate-lemma miner (`scripts/mine_duplicate_lemmas.py`) scanned all `2,159` built-`.olean` RH source files (`559,137` lines, `21,951` theorem/lemma decls) and identified `66` cross-file structural duplicate clusters (`20` exact, `13` same-proof, `7` skeleton, `26` near; `544` heuristic recoverable lines).
    - Note: `grh_stage12_deep.py`'s earlier 68-file staging draft still had compilation errors and is not counted in the 60/60 strict pass.

---

## Known limitations

Each item comes from the adversarial review of 2026-11-27, which reproduced it on the published code.

1. **`sbir-cli --arena` fragment boundaries.** Upgraded in Phases 19–20 into a `#![forbid(unsafe_code)]` Lean 4 `lean4export` NDJSON CIC kernel checker with context-aware `infer_type`/`whnf`/`def_eq` caches and independent single-motive recursor reconstruction (`arena_kernel.rs`, `54/54` Arena tests: `10 accept_*`, `25 invalid_*`, `4 decline_*`). Accepts real Lean 4 exports (`propIdA.ndjson`, `ai_slop.ndjson`, and the first `268` `Init` declarations of `challenge_rooted.ndjson`/`compact_rooted_v2.ndjson`), and still declines (`exit 2`, fail-closed) on mutual/nested inductives (e.g. `Lean.Syntax` / `Array Lean.Syntax`), string literals, custom non-standard axioms, unknown record kinds, and fuel exhaustion.
2. **Python reference.**
   - Before 2026-11-27 it ignored every step rule except three, skipped record validation, and accepted invalid certificates. Fixed: it now validates records and declines what it does not implement.
   - In 1,600 fuzzed certificates it accepted none that Rust rejected; before the fix it accepted 159.
3. **GPU / host C++ kernel.** Before 2026-11-27 it accepted unchecked typing steps and segfaulted on one crafted input. Fixed:
   - it validates records;
   - it bounds-checks the `E_EVAL` right-hand-side literal, which caused the crash;
   - it declines any rule it checks only for shape;
   - the device runners validate on the host before upload.

   The hardened kernels compile for `gfx1100` (AMD HIP) and `sm_80` (CUDA PTX) with `0` floating-point instructions and were re-certified live on an AMD RX 7900 XTX (`bench/results_rx7900xtx.json`: `138,928.8 certs/s`, `71.979 ms` end-to-end for `10,000` certs, `cpu_gpu_mismatches = 0`, `13/13` 6-way quorum receipts).
4. **`verify-receipt`.** Before 2026-11-27 it re-ran nothing: a forged receipt for a garbage file with five nonexistent checkers passed. **Fixed** (schema v2): it now re-runs the checkers on the shipped input, as described in the receipts row above. The forged receipt, an edited verdict with a recomputed checksum, a tampered input and a missing input all fail.
5. **Literal typing and `W_NAT_OP` were not bound to `Nat` (unsound in Rust and C99).** Before 2026-11-27, two exploits worked:
   - `T_LIT_NAT` and `T_LIT_DYADIC` accepted a literal at any constant type. A one-step certificate `LitNat 5 : False` was **accepted** by both Rust and C99.
   - `W_NAT_OP` ignored the applied function. One opaque axiom `c` could be claimed to reduce `c 6 7` to both `42` and `13`, giving `42 ≡ 13`, which Rust **accepted**.

   **Fixed by errata 1** ([spec/RULE_TABLE_v1.md §2a](spec/RULE_TABLE_v1.md)), the same way in Rust, C99, the GPU/host C++ core and Python:
   - A certificate designates `Nat`, `BitString`, `DyadicBall` and the 15 `Nat` operations as **builtin constants**: bodyless, parameter-free axioms flagged `DEP_FLAG_BUILTIN` (bit 5), with an id in `aux0`.
   - Each builtin's type must have the exact required shape, and each id may appear at most once.
   - The literal rules accept only the builtin types, and `W_NAT_OP` accepts only when the head is the builtin for the claimed operation.
   - `C99 T_LIT_BITSTRING` now also checks `bit_len`, as Rust does.

   **New trust assumption, reported:**
   - The model that interprets each builtin as ℕ, bit strings, dyadic balls or the stated function satisfies every rule. This argument is on paper only; it is not formalised.
   - `BEQ` and `BLE` builtins are Nat-valued (`0`/`1`), unlike Lean's `Bool`-valued `Nat.beq`.
   - Accepting receipts list `BUILTINS_V1`.

   **Format change:** certificates that typed literals at an arbitrary constant are now rejected. None of the 14 corpus certificates did.
6. **`E_EVAL` / `C_EVAL` did not bind `lhs` (unsound in all checkers).** Before 2026-11-27 they accepted any closed `lhs`. For example, the shipped `accept_bitvec256_clmul` asserted `LitBitString(0x57) ≡ LitNat(1)`, and every checker accepted it.

   **Fixed by errata 2** ([spec/RULE_TABLE_v1.md §3.5](spec/RULE_TABLE_v1.md)), in Rust, C99, the GPU/host C++ core and Python:
   - `E_EVAL` certifies only that "the VM program evaluates to the literal `rhs`".
   - Its `lhs` must be the same literal as `rhs`, so `C_EVAL` can conclude only `rhs ≡ rhs`.
   - This removes a capability and adds no trust assumption. A program's meaning as a proposition comes from Lean (`CertGoal.check_sound`).
   - The four regenerated fixtures and the Lean-emitted certificates (which already had `lhs == rhs`) accept. The four old fixture files are rejected by every checker.
   - The Python reference's old closedness check read the wrong field. That is fixed as well.
   - **The `receipts/` files for the four Rust fixtures now describe certificates that no longer exist or no longer pass.**
7. **Formal results.** They cover models, not code (see the table above).
8. **CI.** Before 2026-11-27 the only CI run failed.
   - Nightly lacked `cargo-clippy`, so the arena, Lean, fuzz and quorum steps never ran.
   - CBMC ran with flags that differ from the documented run, and failed an unwinding assertion.
   - The fuzzer looked only for `.exe` binaries.
   - UBSan recovered silently instead of failing.
   - The formal job could not fail the workflow (`continue-on-error`).

   **Fixed in `.github/workflows/ci.yml`:**
   - Rust is pinned to 1.85 for tests and Clippy, with nightly used only for Miri.
   - Clippy is clean under `-D warnings`.
   - Fixtures and Lean-emitted certificates must match `receipts/inputs/` byte for byte.
   - UBSan and ASan abort on undefined behaviour.
   - Coq and CBMC (`run_cbmc.sh`) gate the workflow. Only Kani stays non-blocking.

   **Replayed in WSL Ubuntu, not on GitHub:**
   - Every step passed except those that need clang, which was not installed. gcc stood in for the sanitizer build.
   - Because of that, `verify-receipt` failed the 7 Lean-lowered receipts, which record a clang checker: 2 agreeing deciders, 3 required. That is the intended behaviour when a recorded checker is missing.
   - Kani and the real GitHub runner were not replayed.
9. **`.sbih` early cutoff limitations.** Fixed in `sbir-cas` (`13/13` tests) and `silicon_build.py`: `#` infinite loop, `}}` depth desync, `where` aux clauses, `public`/`meta`/`module`/`include`/`omit`/`run_cmd`/`seal`/`irreducible_def`/`alias` starters, `match |` inside theorem types, `module_name` in CAS keys, and transitive exported closure hashing (`SBIR-EXPORT-v1`, `4/4` rebuilds on `baseScale := 3 -> 7`). Remaining limitation: `.sbih` is still a lexical token hash without elaboration, and Mathlib/manifest changes are not tracked.

---

## Repository Layout

- `spec/` — [SBIR_v1.md](spec/SBIR_v1.md), [SBIR_v2_SPEC.md](spec/SBIR_v2_SPEC.md) (Mathlib-complete draft), [RULE_TABLE_v1.md](spec/RULE_TABLE_v1.md), [THREAT_MODEL.md](spec/THREAT_MODEL.md).
- `checker/` — Frozen `#![no_std]`/`#![forbid(unsafe_code)]` Rust TCB (`sbir-format`, `sbir-core`, `sbir-inductive`, `sbir-cli`, `sbir-mutants`), ISO C99 micro-checker (`sbir-c99/`), and dual-vendor integer GPU kernels (`sbir-gpu/`).
- `lean/` — Lean 4.37 (`Init`-only) `SiliconIR` library (`Primitives`, `EvalVM`, `Verify`, `Lower`, `Pipeline`) and CLIs (`silicon-emit`, `silicon-lower`, `silicon-pipeline`, `silicon-export`, `silicon-hammer-shrink`, `silicon-strict-deps`).
- `tools/` — Standalone zero-external-crate untrusted Rust tools (`0` added TCB LoC):
  - `tools/sbir-opt/` — `.sbir` LTO compactor & `.sbih` diff tool.
  - `tools/sbir-spine/` — Proof-spine collapser v3 (`collapse`, `collapse-big`, `--all-roots`, `hybrid-shrink`, `rh-audit`).
  - `tools/sbir-spine-stream/` — Out-of-core bounded-RAM streaming compactor & lossless `.sbirpack` binary archive (`<= 16 GB` budget).
  - `tools/sbir-cas/` — Content-Addressed Storage & `.sbih` Early-Cutoff DAG planner.
- `ref-checker/` — Partial Python 3 reference checker (`sbir_ref.py`); declines rules it does not implement.
- `quorum/` & `receipts/` — quorum runner and re-checking verifier (`sbir_quorum.py`), schema-v2 receipts, their inputs (`receipts/inputs/`) and the superseded v1 receipts.
- `fuzz/` & `arena/` — 4-way differential fuzzer (`diff_fuzz.py`) and `leanprover/lean-kernel-arena` container/tests.
- `formal/rocq/` — Coq/Rocq 8.18 formalization of the abstract `SBIR` core (`SBIR_v1.v`, executable `checkTrace`, `DefEq`, `coqchk` 0 axioms); see Verification status.
- `aws/` — Parameterized on-demand EC2 + `con-ron` runner templates (`--dry-run` default).
- `scripts/` — Verification, strict Layer-5 Lean meta verifier (`verify_layer5_strict.py`), incremental build, merge-train, and `.lean` compression drivers.
- `docs/` — RFC series ([RFC-001](docs/rfcs/RFC-001-kernel-elab-env-split.md)–[RFC-005](docs/rfcs/RFC-005-consumer-incremental-compiler.md)), formal verification receipts, compression reports, interactive motion-graphics artifact ([RHProofCompression.jsx](docs/RHProofCompression.jsx)), and upstream submission drafts.

---

## Quickstart

### Rust TCB & Untrusted Tools (Zero External Crates)

```bash
# Rust checker workspace (76/76 tests)
(cd checker && cargo test --workspace --offline)

# Standalone untrusted tools (0 added TCB LoC)
(cd tools/sbir-opt && cargo test --offline)          # 3/3 tests
(cd tools/sbir-spine && cargo test --offline)        # 21/21 tests
(cd tools/sbir-cas && cargo test --offline)          # 13/13 tests
(cd tools/sbir-spine-stream && cargo test --offline) # 12/12 tests
```

### Lean 4.37 (`v4.37.0-rc1`) & Early-Cutoff Incremental Demo

```bash
lake build
lake build silicon-strict-deps
python scripts/silicon_build.py --bench-cas-demo
```

### Quorum, Merge Train & Full Verification (Windows / PowerShell)

```powershell
python quorum\sbir_quorum.py verify-receipt receipts\*.receipt.json
python scripts\merge_train.py --self-test
.\scripts\verify_all.ps1
```

## License

Dual-licensed under [Apache-2.0](LICENSE-APACHE) and [MIT](LICENSE-MIT).
