/-
  SiliconIR.Examples.LowerTargets
  Lean 4.37 declarations demonstrating hard Core-vs-Presentation separation:
  1. `impTransA` and `impTransB`: alpha-identical proofs with completely different
     binder names and presentation — MUST produce bit-identical `.sbir` bytes and
     `core_merkle_root`, while their untrusted `.sbview` sidecars differ!
  2. `badNativeDecide`: uses `native_decide` (`Lean.ofReduceBool`) — MUST be rejected
     by `PolicyGate` before crossing the boundary!
-/

namespace SiliconIR.Examples.LowerTargets

/-- Clean theorem A: implication transitivity with binder names `P Q R hpq hqr hp`. -/
theorem impTransA (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) (hp : P) : R :=
  hqr (hpq hp)

/-- Clean theorem B: alpha-identical to `impTransA` with completely different binder names
    `α β γ f g x` — MUST emit BIT-IDENTICAL `.sbir` bytes! -/
theorem impTransB (α β γ : Prop) (f : α → β) (g : β → γ) (x : α) : γ :=
  g (f x)

/-- Clean polymorphic identity in Prop (pure Sort/Pi/Lam/BVar, zero external deps). -/
theorem propIdA (A : Prop) (a : A) : A := a

/-- Alpha-identical to `propIdA` with different binder names `Hypothesis proof`. -/
theorem propIdB (Hypothesis : Prop) (proof : Hypothesis) : Hypothesis := proof

/-- Universe-polymorphic identity function across all universes `Sort u`. -/
def polyId.{u} (α : Sort u) (x : α) : α := x

/-- Clean inductive type with 2 constructors lowered directly to `DEP_INDUCTIVE` + `DEP_CTOR` + `DEP_REC`. -/
inductive MyBool : Type where
  | ff : MyBool
  | tt : MyBool

/-- Clean Prop inductive structure (`MyAnd`) checked by `sbir-inductive`. -/
inductive MyAnd (P Q : Prop) : Prop where
  | intro : P → Q → MyAnd P Q

/-- Negative control: uses `native_decide` (`Lean.ofReduceBool`), which MUST be rejected
    by `PolicyGate`! -/
theorem badNativeDecide : (2 : Nat) + 2 = 4 := by native_decide

end SiliconIR.Examples.LowerTargets
