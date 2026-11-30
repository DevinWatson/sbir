# Threat Model & Trust Boundaries (`lean-silicon-ir`)

## 1. What Is Trusted (TCB)

Only the following components sit below the hard trust boundary:
1. The `SBIR v1` wire format and rule specification (`spec/SBIR_v1.md`, `spec/RULE_TABLE_v1.md`).
2. The zero-dependency `#![no_std]` checker (`checker/sbir-format`, `checker/sbir-core`, `checker/sbir-inductive`), cross-checked by the independent clean-room reference checker (`ref-checker/sbir_ref.py`) and Lean Kernel Arena comparators (`nanoda`, `Lean4Lean`, `leanchecker`).
3. For proofs using `E_EVAL` (`SBIR_EXACT_VM_V1`), the exact integer/bit-string/dyadic semantics, which are formally modeled and proved sound via a reflection theorem in Lean 4 (Phase 2) and flagged explicitly in every receipt (`assumptions: ["E_EVAL_V1"]`).

## 2. What Is Explicitly Untrusted (Outside TCB)

- Lean 4's parser, macro expander, elaborator (`Elab`/`MetaM`), typeclass synthesis (`SynthInstance`), tactics (`simp`, `omega`, `grind`, `by silicon_cert`), and pretty-printer/delaborator.
- Any human-math or paper-math frontend syntax.
- All floating-point computations (`f32`/`f64`), GPU search heuristics, SMT solvers, and neural provers.
- The `.sbview` presentation sidecar (names, macro scopes, source spans).

## 3. Forbidden Shortcuts (Refused at Boundary)

- `Lean.ofReduceBool` / `native_decide` (pulls the Lean compiler/runtime into the TCB).
- `sorry`, `partial`, `unsafe`, `@[implemented_by]`.
- Floating-point engines (`exact_integer == 0` in `ENGINE_TABLE`).
- Statement-only dependency installation for unfoldable `Def`/`Thm` constants.
- Treating `INCONCLUSIVE` (budget exhaustion, limb overflow, `DEVICE_LIMIT`) as `Accept`.
- Claiming CPU/GPU bit-identity proves specification soundness (it proves implementation/hardware agreement only).

## 4. Non-Vacuity Gate for Mechanized Soundness Proofs

Every Lean 4 theorem of the form `HasType Γ t Empty → False` or `EvalSound Γ prog → ...` in this repository MUST pair with a kernel-checked `Nonempty` witness for its context/environment preconditions and pass `#print axioms` restricted to `{propext, Classical.choice, Quot.sound}`.
