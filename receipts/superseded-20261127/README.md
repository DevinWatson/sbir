# Superseded receipts (schema v1, before 2026-11-27)

These are the receipts published with v0.1.0. They are kept as history and are **not valid**:

- 4 of them describe fixture files that were regenerated under errata 2 (E_EVAL lhs == rhs). Their inputs no longer exist.
- 7 of them record a unanimous 5-checker ACCEPT for the Lean-lowered certificates. That ACCEPT was reached only because the Python reference and the host C++ core ignored the typing rules those certificates use. Both now decline them.
- v1 `verify-receipt` re-ran nothing. A forged receipt for a garbage file passed it.

`python quorum/sbir_quorum.py verify-receipt "receipts/superseded-20261127/*.receipt.json"` now re-runs the checkers. 11 of the 14 fail. The 3 `lean_out` ones still re-check, with rebuilt binaries.

The current receipts are in `receipts/` (schema v2), and their inputs are in `receipts/inputs/`.
