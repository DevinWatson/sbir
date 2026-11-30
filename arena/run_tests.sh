#!/usr/bin/env sh
# Run every arena/tests/*.ndjson through `sbir-cli --arena` and compare the exit
# code with the one its file-name prefix promises:
#   accept_*   -> 0 (verified by the Lean 4 CIC kernel + SBIR structural guards)
#   invalid_*  -> 1 (a definite structural, axiom, inductive, or typing error)
#   decline_*  -> 2 (outside the verified fragment: custom axioms, strVal,
#                    empty/meta-only streams, unknown record kinds, fuel limits)
# Usage: arena/run_tests.sh [path/to/sbir-cli]
set -u
CLI="${1:-./checker/target/release/sbir-cli}"
DIR="$(dirname "$0")/tests"
fail=0
n=0
for f in "$DIR"/*.ndjson; do
  name="$(basename "$f")"
  case "$name" in
    accept_*)  exp=0 ;;
    invalid_*) exp=1 ;;
    decline_*) exp=2 ;;
    *) echo "FAIL $name: unknown prefix (use accept_, invalid_, or decline_)"; fail=1; continue ;;
  esac
  "$CLI" --arena < "$f" > /dev/null 2>&1
  got=$?
  n=$((n + 1))
  if [ "$got" -ne "$exp" ]; then
    echo "FAIL $name: exit $got, expected $exp"
    fail=1
  else
    echo "ok   $name: exit $got"
  fi
done
echo "$n arena tests run"
exit $fail
