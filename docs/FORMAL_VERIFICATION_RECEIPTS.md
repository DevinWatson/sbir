# Formal Verification Receipts & Exact Verified Scope

All WSL Ubuntu (`x86_64`) formal prover runs below were recorded against `<REPO_ROOT>` (with `sbir-format` copied to `/tmp/sbir-kani-p19/` for Kani to avoid Windows `target/` lock contention). Following Phase 19 (`SBIR v2` core + Arena CIC kernel), Rust workspace tests stand at **74/74 PASS** (`0` warnings).

## Summary Status & Exact Verified Scope

| Layer | Prover / Tool | Result & Exact Scope |
| :--- | :--- | :--- |
| Rocq / Coq Kernel (`formal/rocq/SBIR_v1.v`) | Coq `8.18.0` (`coqc` + `coqchk`) | **Closed (`0` `Admitted`, `0` axioms):** executable `checkTrace`, `term_eqb` level checks, `DefEq` (`T_CONV`/`W_BETA`), `checkTrace_sound`, `checkTrace_consistent`, `validTrace_sound`, `consistency`, `sbirCtxOk_nonempty` on the abstract `SBIR` core model (separate from the Rust/C99 code) |
| Lean 4.37 Metatheory (`lean/SiliconIR/Verify/`, `EvalVM/Soundness.lean`) | Lean `v4.37.0-rc1` (`Init` only) | **27** audited theorems (`{propext, Classical.choice, Quot.sound}`): `SbirSoundness.lean` now includes `T_CONV`/`W_BETA` (`defEq_sound`, `checkTrace_sound`, `checkTrace_consistent`, `consistency`, `sbirCtxOk_nonempty`); `EvalVM/Soundness.lean` proves bytecode stack-VM soundness (`DyExpr.compile_evalVM`, `DyExpr.evalVM_compile_sound`); `BigNatSoundness.lean` covers core add/mul/divmod/shift primitives |
| C99 Micro-Checker (`checker/sbir-c99/`) | CBMC `5.95.1` / `6.11.0` (`run_cbmc.sh`) | **14/14** bounded harnesses under `-DSBIR_BMC_SMALL_BOUNDS` (`4096->8`, `512->8`) with `--unwinding-assertions`, including `harness_check_buffer_symbolic` and `harness_bitstring_word_overflow` |
| Rust Format Parser (`checker/sbir-format/`) | Kani `0.68.0` (`CBMC 6.11.0`) | **6/6** CI-safe harnesses (`7m 04s` total, `2.54 GB` peak RSS): `parse_header`, `parse_structural` (truncated + symbolic sec0 bounds), `Sha256` (concrete 64B block), `verify_merkle` (concrete `decl_digest` Leaf 0 + sec0 mismatch), and `validate_internals` (exhaustive over `2^128` 16-byte level records); **NOT** `sbir-core` or `sbir-inductive` |
| Rust Tests, `no_std`, Miri (`checker/`) | `cargo test`, `--no-default-features`, `miri` | **74/74** workspace tests PASS (`3` `sbir-format`, `70` `sbir-mutants` incl. 7 `SBIR v2` suites, `1` `sbir-cli`), `0` warnings; Miri `0` UB on `sbir-format` |
| C99 Production Binary (`sbir_micro_gcc.exe`) | `gcc -std=c99 -O2 -Wall -Wextra -Werror -pedantic` | **14/14** `.sbir` certificates verified (`0` warnings) |

## Tool Versions

| Prover / Compiler | Exact Version |
| :--- | :--- |
| Rocq / Coq (`coqc`, `coqchk`, `coqtop`) | `The Coq Proof Assistant, version 8.18.0` (`OCaml 4.14.1`) |
| CBMC (Ubuntu `apt`) | `5.95.1 (cbmc-5.95.1)` |
| CBMC (Kani bundle) | `6.11.0 (cbmc-6.11.0)` with `CaDiCaL 3.0.0` |
| Kani Rust Verifier | `Kani Rust Verifier 0.68.0 (cargo plugin)` |
| GCC (Ubuntu) | `gcc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0` |

---

## 1. Rocq / Coq Kernel Verification (`formal/rocq/SBIR_v1.v`)

- **Status:** **PASSED** (`0` errors, `0` `Admitted`, `0` custom axioms).
- **Fixes Applied to `formal/rocq/SBIR_v1.v`:**
  - Replaced `destruct (Nat.eqb_spec (level_eval v u) 0); lia` in `imax_one_left` with `destruct (level_eval v u); reflexivity` (avoiding `simpl` + `Nat.max` mismatch).
  - Changed `BASE` from transparent `4294967296` (which caused `Init.Nat.of_num_uint` stack overflow in `simpl`) to `Nat.pow 2 32` with `BASE_ne_0` and `Opaque BASE`.
  - Split `addLimbsAux` using a structurally-recursive `addLimbsTail` helper (`toNat_addLimbsTail`, `toNat_addLimbsAux`) so Coq's termination checker and `lia` (with `revert Hdiv; generalize ...`) discharge cleanly.
- **Exact Commands Run:**
  ```bash
  cp <REPO_ROOT>/formal/rocq/SBIR_v1.v /tmp/sbir-coq/
  cd /tmp/sbir-coq
  coqc SBIR_v1.v
  coqchk -R . '' SBIR_v1
  ```
- **Exact Outputs:**
  - `coqc SBIR_v1.v`: exit code `0`, 0 errors, 0 warnings.
  - `coqchk -R . '' SBIR_v1`: `Modules were successfully checked` (exit code `0`).
  - `Print Assumptions` in `coqtop -q -R . ''`: all top-level theorems reported **`Closed under the global context`**:
    - `imax_zero_right`
    - `imax_one_left`
    - `imax_succ_succ`
    - `implies_congr`
    - `toNat_normalize`
    - `toNat_addLimbs`
    - `checkTrace_sound`
    - `checkTrace_consistent`
    - `defEq_sound`
    - `validTrace_sound`
    - `consistency`
    - `sbirCtxOk_nonempty`

---

## 2. CBMC Bounded Model Checking (`checker/sbir-c99/cbmc_harness.c` + `sbir_micro.c`)

- **Native ISO C99 Build & Execution (`gcc 13.3.0`):**
  ```bash
  cd <REPO_ROOT>/checker/sbir-c99
  gcc -std=c99 -Wall -Wextra -Werror -pedantic sbir_micro.c cbmc_harness.c -o /tmp/cbmc_harness_native && /tmp/cbmc_harness_native
  ```
  - Output: `cbmc_harness: 500x14=7000 property checks PASSED` (exit code `0`).
- **Refactors in `cbmc_harness.c`:**
  - Replaced 848-iteration zeroing loops with C99 `= {0}` aggregate initialization.
  - Split `harness_bignat_ops`, `harness_dyadic_outward_rounding`, and `harness_level_eq` into single-operation harnesses (`harness_bignat_add`, `harness_bignat_mul`, `harness_bignat_div_rem`, `harness_dyadic_add`, `harness_dyadic_sub_zero`, `harness_dyadic_mul`, `harness_dyadic_cmp`, `harness_level_eq_imax_zero`, `harness_level_eq_imax_one`, `harness_level_eq_param`) for tractable CBMC SSA/SAT solving.
  - Note: `--unsigned-overflow-check` is omitted for `sha256_compress` because SHA-256 intentionally relies on well-defined C99 `uint32_t` modular wrap-around arithmetic (`mod 2^32`).
- **Compact Symbolic Bounds (`-DSBIR_BMC_SMALL_BOUNDS` Transparency Note):**
  - Production C99 bounds in `sbir_micro.h` / `sbir_micro.c` (`SBIR_MAX_LIMBS_CAP = 4096u`, `MAX_TRAV_STACK = 512u`, `MAX_IMAX_PARAMS = 12u`, `MAX_MF_PARAMS = 16u`, `SBIR_LVL_STK_CAP = 64u`) remain **100% unchanged** by default.
  - Exclusively under `#ifdef SBIR_BMC_SMALL_BOUNDS` (used only for tractable SAT/BMC proofs in CBMC 6.11.0), those static array bounds are compacted to `SBIR_MAX_LIMBS_CAP = 8u`, `MAX_TRAV_STACK = 8u`, `MAX_IMAX_PARAMS = 4u`, `MAX_MF_PARAMS = 4u`, and `SBIR_LVL_STK_CAP = 8u`.
  - Native C99 property tests (`500x14=7000`) pass both with and without `-DSBIR_BMC_SMALL_BOUNDS`, and production `sbir_micro_gcc.exe` (built **without** `-DSBIR_BMC_SMALL_BOUNDS` using `-std=c99 -O2 -Wall -Wextra -Werror -pedantic`) passes **14/14** `.sbir` certificates in `fixtures/`, `lean_out/`, and `lean_lower_out/` (`0` warnings).
- **Verified CBMC 5.95.1 / 6.11.0 Harnesses (`14/14 VERIFICATION SUCCESSFUL`):**
  All 12 harnesses verified with `/root/.kani/kani-0.68.0/bin/cbmc -DCBMC -DSBIR_BMC_SMALL_BOUNDS sbir_micro.c cbmc_harness.c --function <fn> --bounds-check --pointer-check --signed-overflow-check --undefined-shift-check --sat-solver cadical --slice-formula --unwinding-assertions`:

  | # | Harness | Unwind Flags | Properties | Verdict |
  | :-: | :--- | :--- | :--- | :--- |
  | 1 | `harness_header_parse` | `--unwind 16 --unwindset sha256_compress.0:17,sha256_compress.1:65,sha256_compress.2:65,mem_cpy.0:33,sbir_parse_view.0:33,sha256_final.1:57` | `0 of 6470 failed` | **`VERIFICATION SUCCESSFUL`** |
  | 2 | `harness_offset_overflow` | `--unwind 65` | `0 of 6464 failed` | **`VERIFICATION SUCCESSFUL`** |
  | 3 | `harness_bignat_add` | `--unwind 10` | `0 of 6469 failed` | **`VERIFICATION SUCCESSFUL`** |
  | 4 | `harness_bignat_mul` | `--unwind 10` | `0 of 6472 failed` | **`VERIFICATION SUCCESSFUL`** |
  | 5 | `harness_bignat_div_rem` | `--unwind 10` | `0 of 6477 failed` | **`VERIFICATION SUCCESSFUL`** |
  | 6 | `harness_dyadic_add` | `--unwind 10` | `0 of 6469 failed` | **`VERIFICATION SUCCESSFUL`** |
  | 7 | `harness_dyadic_sub_zero` | `--unwind 10` | `0 of 6471 failed` | **`VERIFICATION SUCCESSFUL`** |
  | 8 | `harness_dyadic_mul` | `--unwind 10` | `0 of 6470 failed` | **`VERIFICATION SUCCESSFUL`** |
  | 9 | `harness_dyadic_cmp` | `--unwind 10` | `0 of 6469 failed` | **`VERIFICATION SUCCESSFUL`** |
  | 10 | `harness_level_eq_imax_zero` | `--unwind 10` | `0 of 6464 failed` | **`VERIFICATION SUCCESSFUL`** |
  | 11 | `harness_level_eq_imax_one` | `--unwind 10` | `0 of 6987 failed` | **`VERIFICATION SUCCESSFUL`** |
  | 12 | `harness_level_eq_param` | `--unwind 10` | `0 of 6987 failed` | **`VERIFICATION SUCCESSFUL`** |
  | 13 | `harness_check_buffer_symbolic` | `--unwind 16 --unwindset sha256_compress.0:17,sha256_compress.1:65,sha256_compress.2:65,mem_cpy.0:33,mem_zero.0:129,sbir_parse_view.0:33,sha256_final.1:57` | `0 of 6993 failed` | **`VERIFICATION SUCCESSFUL`** |
  | 14 | `harness_bitstring_word_overflow` | `--unwind 10` | `0 of 6987 failed` | **`VERIFICATION SUCCESSFUL`** |

---

## 3. Kani Rust Verifier (`checker/sbir-format/src/kani_proofs.rs`)

- **Setup:** `rustc 1.100.0`, `cargo 1.100.0`, `kani-verifier v0.68.0` (`CBMC 6.11.0`) in WSL Ubuntu, copying `sbir-format` to `/tmp/sbir-kani/` to avoid Windows `target/` lock contention.
- **Architectural Refactor (`checker/sbir-format/src/view.rs`):**
  - Factored `SbirView::parse` into `SbirView::parse_header` (128-byte header validation), `SbirView::parse_structural` (header + section directory order/alignment/checked-bounds/padding/trailing-bytes validation without SHA-256), and `SbirView::verify_merkle` (per-section SHA-256 + 12-leaf Merkle root), followed by `validate_internals` in `SbirView::parse` (preserving exact error ordering and zero behavior change).
- **Verified Kani 0.68.0 Harnesses (`6/6 VERIFICATION:- SUCCESSFUL`, total `7m 04.49s`, peak RSS `2,597.7 MB` / `~2.54 GB` under GitHub's 7 GB runner):**
  1. `kani_header_parse_panic_free` (`#[kani::unwind(10)]`, arbitrary 128-byte & truncated slices):
     - Result: `SUMMARY: ** 0 of 165 failed (4 unreachable)` — **`VERIFICATION:- SUCCESSFUL`** (`0:11.45`, peak RSS `278.5 MB`).
  2. `kani_parse_structural_truncated_panic_free` (`#[kani::unwind(10)]`, arbitrary truncated slice `< DIR_END`):
     - Result: `SUMMARY: ** 0 of 305 failed (38 unreachable)` — **`VERIFICATION:- SUCCESSFUL`** (`0:17.49`, peak RSS `548.9 MB`).
  3. `kani_parse_structural_symbolic_sec0_bounds_panic_free` (`#[kani::unwind(12)]`, concrete header + sections `1..10`, symbolic section 0 `kind`/`rec_sz`/`rec_cnt`/`flags`/`off`/`blen`):
     - Result: `SUMMARY: ** 0 of 324 failed (4 unreachable)` — **`VERIFICATION:- SUCCESSFUL`** (`3:23.61`, peak RSS `2,597.7 MB`).
  4. `kani_sha256_panic_free` (`#[kani::unwind(66)]`, concrete 64-byte block):
     - Result: `SUMMARY: ** 0 of 521 failed (7 unreachable)` — **`VERIFICATION:- SUCCESSFUL`** (`0:58.36`, peak RSS `1,506.8 MB`).
  5. `kani_verify_merkle_section0_mismatch_panic_free` (`#[kani::unwind(66)]`, concrete `decl_digest` hashed in Leaf 0 + section-0 digest mismatch rejection):
     - Result: `SUMMARY: ** 0 of 844 failed (22 unreachable)` — **`VERIFICATION:- SUCCESSFUL`** (`1:59.34`, peak RSS `2,074.5 MB`).
  6. `kani_validate_internals_symbolic_level_record` (`#[kani::unwind(17)]`, exhaustive over all `2^128` 16-byte `LEVELS` records):
     - Result: `SUMMARY: ** 0 of 1368 failed (186 unreachable)` — **`VERIFICATION:- SUCCESSFUL`** (`0:14.24`, peak RSS `356.3 MB`).
- **Windows Rust Verification (`checker/`):**
  - `cargo test --workspace --offline`: **74/74** tests PASS (`3` in `sbir-format`, `70` in `sbir-mutants` incl. 7 `SBIR v2` suites, `1` in `sbir-cli`), `0` warnings.
  - `cargo check -p sbir-format --no-default-features --offline`: PASS (`#![no_std]`, `#![forbid(unsafe_code)]`, `0` warnings).
  - `cargo +nightly miri test -p sbir-format --offline`: **3/3** tests PASS (`0` UB).
  - **Scope Note:** The 6 Kani harnesses cover `parse_header`, `parse_structural` (truncated + symbolic sec0 bounds), `Sha256` (concrete 64B block), `verify_merkle` (concrete `decl_digest` Leaf 0 + section-0 mismatch path), and `validate_internals` (exhaustive 1-record `LEVELS`) — they do **not** cover full multi-section `verify_merkle` or `sbir-core` / `sbir-inductive`.
