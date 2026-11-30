# `lean-silicon-ir` Kernel Arena Checker (`sbir-cli --arena`)

This directory packages `sbir-cli` for the `leanprover/lean-kernel-arena` exit-code protocol, reading `lean4export` v3.1+ NDJSON on standard input.

## Verified vs. Declined Fragment

`sbir-cli --arena` combines the SBIR structural guards (`sbir-core` / `sbir-inductive`) with a clean-room, `#![forbid(unsafe_code)]`, zero-external-crate Lean 4 CIC kernel (`checker/sbir-cli/src/arena_kernel.rs`). It operates under strict **fail-closed discipline**: any declaration or expression outside the verified fragment returns `DECLINE (2)`, never `ACCEPT (0)`.

### What is verified (`ACCEPT = 0`)
- **Universe levels:** exact `level_leq` / `level_eq` over `Zero`, `Succ`, `Max`, `IMax`, and `Param` (with `IMax` case-splitting over universe parameters) and `levelParams` binding checks.
- **Bidirectional CIC type inference:** `BVar`/`FVar` local context (including `let`-bindings with values), `Sort`, `Const` (level arity & parameter instantiation), `App`, `Lam`, `Pi` (`IMax`), `Let`, `Proj` (1-ctor structures, enforcing Lean 4's `Prop`-struct projection rule), and `NatVal` after validation of the primitive two-constructor `Nat` family.
- **WHNF & Definitional Equality:** `β`-reduction, `ζ`-reduction (`let` + local `FVar` unfolding), lazy `δ`-unfolding by reducibility height, `proj`-reduction, `ι`-reduction (recursor `rules` + `NatVal` + `k: true` subsingleton elimination), `Quot.lift` reduction, literal conversion for `Nat.zero` and `Nat.succ`, arithmetic by unfolding checked definitions, proof irrelevance, function η-conversion, and 1-ctor non-`Prop` structure η-conversion.
- **Declarations:**
  - `axiom`: standard axioms `{propext, Classical.choice, Quot.sound}` only;
  - `def` / `thm`: `infer(type) ~> Sort(_)`, `def_eq(infer(value), type)`, and `Prop` (`Sort 0`) check for `thm`;
  - `inductive` (non-mutual 1-type): `Sort` result check, strict positivity of constructor arguments, constructor field universe checks (when not `Prop`), `Prop` large-elimination rules, and reconstruction of single-motive indexed recursor types and computation rules from the constructor telescopes;
  - `quot`: `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` arity, binder, and sort checks.

### What is rejected (`REJECT = 1`)
- Malformed JSON, duplicate/missing/forward-reference IDs, cycles, loose bound variables, duplicate/anonymous declarations, wrong level arity, unbound universe parameters.
- Banned axioms: `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `*._native.native_decide.ax_*`.
- Typing errors: `theorem` not in `Prop`, `def`/`thm` value type mismatch, `App` argument mismatch, `Let` value mismatch, `Prop`-to-`Type` projection.
- Inductive/quotient errors: `isProp` flag mismatch, non-strictly-positive inductive, constructor field universe too large, invalid `Prop` large elimination, malformed `Quot` declaration.

### What is declined (`DECLINE = 2`)
- Empty / metadata-only streams (0 declarations).
- Non-standard custom axioms outside `{propext, Classical.choice, Quot.sound}` (and not in the banned list).
- Mutual or nested inductives, `unsafe` / `partial` declarations, `opaque` declarations, string literals (`strVal`), `natVal` exceeding `u64`, unknown record kinds.
- Type inference, WHNF, `def_eq`, universe-level fuel exhaustion, or recursion depth limit exceeded.

## Declaration checking on shared expressions

Each declaration checker memoizes inferred types, weak-head normal forms and conversion results. A key holds its expression alive and includes the identity of the local context. WHNF keys also distinguish full unfolding from the reduction mode used by lazy conversion. Each table holds at most 32,768 entries. Cache misses still consume finite fuel.

For a single-motive eliminator, the checker reconstructs the motive, constructor cases, induction hypotheses and recursive calls. It checks binder annotations and the supplied computation rules before installing the generated rules. K reduction requires a proposition with one fieldless constructor and agreement of all indices at the use site.

The [real-export report](../spine_bench/rh_slice_a/arena_rh_report.json) records process exit codes, original input hashes, declaration counts and integer wall times for both checkers. The rooted exports contain a nested recursive field of type `Array Lean.Syntax` and three associated motives. Both the arena kernel and the required SBIR structural pass limit the admissible occurrences of the family in constructor fields.

## Configuration (`arena/checker.json`)

[`arena/checker.json`](checker.json) declares the metadata and invocation contract:

- **Name:** `sbir-core`
- **License:** `Apache-2.0 OR MIT`
- **Command:** `./checker/target/release/sbir-cli --arena`
- **Input Format:** `lean4export-ndjson-v3.1`

## Test suite (`arena/tests/`)

Each test's file-name prefix gives its expected exit code:

- `accept_*` → `0`
- `invalid_*` → `1`
- `decline_*` → `2`

| Test Case | Exit | What it checks |
|---|---|---|
| `accept_valid_prop_id.ndjson` | `0` | Valid polymorphic `Prop` identity theorem. |
| `accept_valid_poly_identity.ndjson` | `0` | Valid universe-polymorphic `Sort (u+1)` identity definition. |
| `accept_beta_eta_proof_irrel.ndjson` | `0` | `β`-reduction, function η-equivalence, and proof irrelevance. |
| `accept_inductive_nat_rec.ndjson` | `0` | `Nat` inductive + `Nat.rec` ι-reduction + `NatVal` reduction. |
| `accept_prop_struct_proj.ndjson` | `0` | Valid `Prop` field projection from a 1-ctor `Prop` structure (`And`). |
| `accept_quot_lift_red.ndjson` | `0` | `Quot` / `Quot.mk` / `Quot.lift` / `Quot.ind` + `Quot.lift` reduction. |
| `decline_meta_only.ndjson` | `2` | Stream with only a `meta` line (0 declarations). |
| `decline_renamed_sorry_axiom.ndjson` | `2` | Unknown custom axiom `mySorry` proving `False` is declined. |
| `decline_string_literal.ndjson` | `2` | String literals (`strVal`) are declined. |
| `decline_unknown_record.ndjson` | `2` | Unknown record kinds are declined. |
| `invalid_false_by_garbage.ndjson` | `1` | `theorem bad : False := Prop` rejected by type-checker. |
| `invalid_sort_in_sort.ndjson` | `1` | `def t.{u} : Sort u := Sort u` rejected by type-checker. |
| `invalid_field_universe_too_large.ndjson` | `1` | `inductive Big : Type \| mk : Type → Big` rejected by universe check. |
| `invalid_theorem_not_prop.ndjson` | `1` | `theorem badThm : Type := Prop` rejected (`Sort 1` ≠ `Prop`). |
| `invalid_prop_to_type_proj.ndjson` | `1` | Projecting a `Type` field out of a `Prop` inductive rejected. |
| `invalid_type_mismatch_app.ndjson` | `1` | Function application argument type mismatch rejected. |
| `invalid_let_type_mismatch.ndjson` | `1` | `let`-binding value type mismatch rejected. |
| `invalid_of_reduce_bool.ndjson` | `1` | Forbidden axiom `Lean.ofReduceBool`. |
| `invalid_native_decide_437.ndjson` | `1` | Forbidden axiom `_native.native_decide.ax_*`. |
| `invalid_sorry_ax.ndjson` | `1` | Forbidden axiom `sorryAx`. |
| `invalid_trust_compiler.ndjson` | `1` | Forbidden axiom `Lean.trustCompiler`. |
| `invalid_non_positive_inductive.ndjson` | `1` | Non-strictly-positive inductive. |
| `invalid_exists_prop_proj.ndjson` | `1` | Large elimination claimed for a non-subsingleton `Prop` inductive. |
| `invalid_two_ctor_prop_large_elim.ndjson` | `1` | Two-constructor `Prop` inductive with `isProp: false` and `allowsLargeElim: true`. |
| `invalid_isprop_flag_mismatch.ndjson` | `1` | `isProp: true` on an inductive in `Type`. |
| `invalid_duplicate_decl.ndjson` | `1` | Two declarations with the same name. |
| `invalid_level_arity.ndjson` | `1` | Constant applied to wrong number of universe levels. |
| `invalid_cyclic_expr.ndjson` | `1` | Cyclic expression reference. |

The shared-DAG fixtures reuse each child twice for 32 levels, with a valid proof and a mismatched argument. The indexed recursor fixtures cover the real exported `Eq.rec` and a wrong constructor field count. Additional fixtures exercise altered recursor types and rules, an invalid K flag, the signature of `propext`, and arithmetic declarations whose body computes a different function from the one suggested by their name.
