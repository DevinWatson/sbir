# `sbir` Kernel Arena Checker (`sbir-cli --arena`)

This directory packages `sbir-cli` for the `leanprover/lean-kernel-arena` exit-code protocol, reading `lean4export` v3.1+ NDJSON on standard input.

## Verified vs. Declined Fragment

`sbir-cli --arena` combines the SBIR structural guards (`sbir-core` / `sbir-inductive`) with a clean-room, `#![forbid(unsafe_code)]`, zero-external-crate Lean 4 CIC kernel (`checker/sbir-cli/src/arena_kernel.rs`). It operates under strict **fail-closed discipline**: any declaration or expression outside the verified fragment returns `DECLINE (2)`, never `ACCEPT (0)`.

### What is verified (`ACCEPT = 0`)
- **Universe levels:** exact `level_leq` / `level_eq` over `Zero`, `Succ`, `Max`, `IMax`, and `Param` (with `IMax` case-splitting over universe parameters) and `levelParams` binding checks.
- **Bidirectional CIC type inference:** `BVar`/`FVar` local context (including `let`-bindings with values), `Sort`, `Const` (level arity & parameter instantiation), `App`, `Lam`, `Pi` (`IMax`), `Let`, `Proj` (1-ctor structures, enforcing Lean 4's `Prop`-struct projection rules including `lean4#14576` and `lean4#16730` guards), and `NatVal` / `BigNat` after validation of the primitive two-constructor `Nat` family.
- **WHNF & Definitional Equality:** `β`-reduction, `ζ`-reduction (`let` + local `FVar` unfolding), lazy `δ`-unfolding by reducibility height, `proj`-reduction, `ι`-reduction (recursor `rules` + `NatVal`/`BigNat` + `k: true` subsingleton elimination + 1-ctor non-`Prop` structure η-expansion), `Quot.lift` reduction, literal conversion for `Nat.zero` and `Nat.succ`, arithmetic by unfolding checked definitions, proof irrelevance, function η-conversion, and 1-ctor non-`Prop` structure η-conversion.
- **Declarations:**
  - `axiom`: standard axioms `{propext, Classical.choice, Quot.sound}` only;
  - `def` / `thm`: `infer(type) ~> Sort(_)`, `def_eq(infer(value), type)`, and `Prop` (`Sort 0`) check for `thm`;
  - `inductive` (single, mutual, and nested): `Sort` result check, strict positivity across mutual groups and nested containers (e.g. `Lean.Syntax` / `Array Lean.Syntax`), constructor field universe checks (when not `Prop`), `Prop` large-elimination rules (including 1-constructor `Prop` inductives whose non-`Prop` fields are determined by return-type indices, such as `Acc.rec`), and reconstruction of single-, mutual-, and nested-auxiliary recursor types and computation rules from constructor telescopes;
  - `quot`: `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` arity, binder, and sort checks.

### What is rejected (`REJECT = 1`)
- Malformed JSON, duplicate/missing/forward-reference IDs, cycles, loose bound variables, duplicate/anonymous declarations, wrong level arity, unbound universe parameters.
- Banned axioms: `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `*._native.native_decide.ax_*`.
- Typing errors: `theorem` not in `Prop`, `def`/`thm` value type mismatch, `App` argument mismatch, `Let` value mismatch, invalid `Prop`-to-`Type` projection.
- Inductive/quotient errors: `isProp` flag mismatch, non-strictly-positive inductive (including phantom-parameter negative occurrences in nested containers), constructor field universe too large, invalid `Prop` large elimination, tampered auxiliary recursor rules, malformed `Quot` declaration.

### What is declined (`DECLINE = 2`)
- Empty / metadata-only streams (0 declarations).
- Non-standard custom axioms outside `{propext, Classical.choice, Quot.sound}` (and not in the banned list).
- `unsafe` / `partial` declarations, `opaque` declarations, unknown record kinds.
- String literals (`strVal`) in default `--arena` mode (opt in via `--enable-str-lit` for fail-closed `strVal` support backed by verified `String`, `Char`, `List`, `Char.ofNat`, `String.ofList` declarations).
- Type inference, WHNF, `def_eq`, universe-level fuel exhaustion, or recursion depth limit exceeded.

## Opt-In String Literal Support (`--enable-str-lit`)

By default (`sbir-cli --arena`), `strVal` expressions return `DECLINE (2)` to preserve the Core SBIR v1 boundary. Passing `--enable-str-lit` enables fail-closed `strVal` checking:
- Strict JSON string unescaping (`\uXXXX` + UTF-16 surrogate pairs, rejecting lone surrogates, invalid escapes, and unescaped control characters).
- Requires verified `Nat`, `String`, `Char`, `List`, `List.nil`, `List.cons`, `Char.ofNat`, and `String.ofList` declarations already in the environment (never synthesizes unchecked constants).
- Types `StrVal(_)` as `String` and checks definitional equality / WHNF / projection / recursor reduction against `String.ofList [Char.ofNat c0, ...]`.

## Declaration Checking on Shared Expressions

Each declaration checker memoizes inferred types, weak-head normal forms, and conversion results. A key holds its expression alive and includes the identity of the local context. WHNF keys also distinguish full unfolding from the reduction mode used by lazy conversion. Each table holds at most 32,768 entries. Cache misses still consume finite fuel.

## Configuration & Container (`arena/checker.json`, `arena/Dockerfile`)

- [`arena/checker.json`](checker.json) declares the metadata and invocation contract (`name`: `sbir-core`, `command`: `/usr/local/bin/sbir-cli --arena`, `input_format`: `lean4export-ndjson-v3.1`).
- [`arena/Dockerfile`](Dockerfile) builds `/usr/local/bin/sbir-cli` completely offline (`cargo build --release -p sbir-cli --offline`, zero external crates) on `rust:1.85-slim-bookworm`.

```bash
# Build and test the Lean Kernel Arena container locally:
docker build -f arena/Dockerfile -t sbir-arena .
docker run --rm -i sbir-arena < arena/tests/accept_nested_list_tree_rec.ndjson
echo $?   # 0 (ACCEPT)

# Or run the full 54-fixture + strlit suite directly:
sh arena/run_tests.sh ./checker/target/release/sbir-cli
```

## Test Suite (`arena/tests/`)

`arena/run_tests.sh` verifies all **54** NDJSON fixtures (`15` `accept_*` → `0`, `35` `invalid_*` → `1`, `4` `decline_*` → `2`), plus `arena/tests/strlit/` (`accept_strlit_basic` and `6` adversarial `invalid_strlit_*` fixtures under `--enable-str-lit`), covering:
-Polymorphic `Prop`/`Type` identities, `β`/`η`/proof-irrelevance, `Nat.rec` + `NatVal`/`BigNat`, `Quot.lift`/`Quot.ind`;
-Real Lean 4.37 `Acc.rec` subsingleton elimination (`accept_acc_rec_real.ndjson`), 1-ctor structure `η`-expansion (`accept_struct_eta_rec.ndjson`), mutual inductives, and nested `List Tree` inductives with auxiliary recursors (`accept_nested_list_tree_rec.ndjson`);
-Forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `_native.native_decide.ax_*`), universe-level and positivity exploits, `lean4#14576` phantom-parameter nested-inductive exploits (`invalid_nested_phantom_neg.ndjson`), `lean4#16730` projection guards, and tampered recursor rules.
