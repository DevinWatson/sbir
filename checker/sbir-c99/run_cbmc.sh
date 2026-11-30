#!/usr/bin/env sh
# Run the 14 CBMC harnesses of cbmc_harness.c exactly as documented in
# docs/FORMAL_VERIFICATION_RECEIPTS.md section 2: one `--function` per harness,
# -DCBMC -DSBIR_BMC_SMALL_BOUNDS, per-harness unwind bounds, and
# --unwinding-assertions (so an insufficient bound is a failure, not a pass).
#
# What these harnesses establish: memory safety (bounds, pointers, overflow,
# shifts) plus a few sanity asserts, on small symbolic inputs. They are not a
# proof that the checker's verdicts are correct.
#
# Usage: checker/sbir-c99/run_cbmc.sh [path/to/cbmc]
set -u
CBMC="${1:-cbmc}"
DIR="$(cd "$(dirname "$0")" && pwd)"
COMMON="-DCBMC -DSBIR_BMC_SMALL_BOUNDS --bounds-check --pointer-check --signed-overflow-check --undefined-shift-check --slice-formula --unwinding-assertions"
# CaDiCaL when this CBMC build has it (faster); otherwise the default solver.
if "$CBMC" --help 2>/dev/null | grep -q -- "--sat-solver"; then
  if "$CBMC" --sat-solver cadical --version >/dev/null 2>&1; then
    COMMON="$COMMON --sat-solver cadical"
  fi
fi
"$CBMC" --version
fail=0
run() {
  fn="$1"; shift
  printf '%-30s ' "$fn"
  out="$("$CBMC" "$DIR/sbir_micro.c" "$DIR/cbmc_harness.c" --function "$fn" $COMMON "$@" 2>&1)"
  rc=$?
  summary="$(printf '%s\n' "$out" | grep -E '^\*\* [0-9]+ of [0-9]+ failed' | tail -1)"
  verdict="$(printf '%s\n' "$out" | grep -E '^VERIFICATION (SUCCESSFUL|FAILED)' | tail -1)"
  echo "${summary:-no summary} ${verdict:-rc=$rc}"
  if [ "$rc" -ne 0 ] || [ "$verdict" != "VERIFICATION SUCCESSFUL" ]; then
    printf '%s\n' "$out" | grep -E 'FAILURE' | head -5
    fail=1
  fi
}
run harness_header_parse --unwind 16 --unwindset sha256_compress.0:17,sha256_compress.1:65,sha256_compress.2:65,mem_cpy.0:33,sbir_parse_view.0:33,sha256_final.1:57
run harness_check_buffer_symbolic --unwind 16 --unwindset sha256_compress.0:17,sha256_compress.1:65,sha256_compress.2:65,mem_cpy.0:33,mem_zero.0:129,sbir_parse_view.0:33,sha256_final.1:57
run harness_offset_overflow --unwind 65
for fn in harness_bitstring_word_overflow \
          harness_bignat_add harness_bignat_mul harness_bignat_div_rem \
          harness_dyadic_add harness_dyadic_sub_zero harness_dyadic_mul harness_dyadic_cmp \
          harness_level_eq_imax_zero harness_level_eq_imax_one harness_level_eq_param; do
  run "$fn" --unwind 10
done
exit $fail
