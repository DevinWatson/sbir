/-
  SiliconIR.Lower.PolicyGate
  Hard Layer 1 -> Layer 2 boundary policy enforcement over Lean 4.37's `Environment`.
  Refuses `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `partial`,
  `@[implemented_by]`, and non-standard axioms before any declaration can cross into `.sbir`.
-/

import Lean.Environment
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.CSimpAttr

namespace SiliconIR.Lower

open Lean

/-- Standard Lean mathematical axioms permitted across the boundary. -/
def standardAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

/-- Explicitly forbidden compiler-in-TCB or soundness-breaking axioms
    (covers both legacy `Lean.ofReduceBool` and Lean 4.37+ `_native.native_decide.ax_*`). -/
def isForbiddenAxiomName (n : Name) : Bool :=
  n == `sorryAx || n == `Lean.ofReduceBool || n == `Lean.ofReduceNat || n == `Lean.trustCompiler ||
  (n.toString.splitOn "_native.native_decide.ax_").length > 1

inductive PolicyViolation where
  | missingConstant (n : Name)
  | forbiddenAxiom (n : Name)
  | nonStandardAxiom (n : Name)
  | unsafeDeclaration (n : Name)
  | opaqueDeclaration (n : Name)
  | implementedByAttribute (n : Name)
  | externAttribute (n : Name)
  | csimpAttribute (n : Name)
  deriving Repr

def PolicyViolation.toString : PolicyViolation → String
  | .missingConstant n => s!"missing constant `{n}`"
  | .forbiddenAxiom n => s!"forbidden axiom `{n}` (banned at SBIR boundary)"
  | .nonStandardAxiom n => s!"non-standard axiom `{n}`"
  | .unsafeDeclaration n => s!"unsafe/partial declaration `{n}`"
  | .opaqueDeclaration n => s!"opaque/partial declaration `{n}`"
  | .implementedByAttribute n => s!"`@[implemented_by]` declaration `{n}`"
  | .externAttribute n => s!"`@[extern]` declaration `{n}`"
  | .csimpAttribute n => s!"`@[csimp]` declaration `{n}`"

/-- Collect all constant names directly referenced inside a kernel `Expr`. -/
def collectExprConsts (e : Expr) (acc : NameSet := {}) : NameSet :=
  match e with
  | .const n _ => acc.insert n
  | .app f a => collectExprConsts a (collectExprConsts f acc)
  | .lam _ t b _ => collectExprConsts b (collectExprConsts t acc)
  | .forallE _ t b _ => collectExprConsts b (collectExprConsts t acc)
  | .letE _ t v b _ => collectExprConsts b (collectExprConsts v (collectExprConsts t acc))
  | .mdata _ b => collectExprConsts b acc
  | .proj n _ s => (collectExprConsts s acc).insert n
  | _ => acc

/-- Collect transitive dependency closure in topological order (dependencies first)
    while enforcing the strict boundary `PolicyGate` (including theorem proof terms!). -/
partial def collectClosureAndAudit (env : Environment) (root : Name)
    (allowNonStdAxioms : Bool := false) : Except PolicyViolation (Array Name) := do
  let rec visit (n : Name) (visited : NameSet) (order : Array Name) :
      Except PolicyViolation (NameSet × Array Name) := do
    if visited.contains n then
      return (visited, order)
    let visited := visited.insert n
    let some ci := env.find? n
      | throw (.missingConstant n)
    if ci.isUnsafe then
      throw (.unsafeDeclaration n)
    if Compiler.getImplementedBy? env n |>.isSome then
      throw (.implementedByAttribute n)
    if isExtern env n then
      throw (.externAttribute n)
    let csimpState := Compiler.CSimp.ext.getState env
    if csimpState.map.contains n || csimpState.thmNames.contains n then
      throw (.csimpAttribute n)
    match ci with
    | .axiomInfo _ =>
      if isForbiddenAxiomName n then
        throw (.forbiddenAxiom n)
      if !allowNonStdAxioms && !standardAxioms.contains n then
        throw (.nonStandardAxiom n)
    | .opaqueInfo _ =>
      throw (.opaqueDeclaration n)
    | _ => pure ()

    let mut refs := collectExprConsts ci.type
    let valOpt : Option Expr := match ci with
      | .defnInfo dv => some dv.value
      | .thmInfo tv => some tv.value
      | .opaqueInfo ov => some ov.value
      | _ => none
    if let some v := valOpt then
      refs := collectExprConsts v refs
    match ci with
    | .inductInfo iv =>
      for a in iv.all do
        refs := refs.insert a
      for c in iv.ctors do
        refs := refs.insert c
    | .ctorInfo cv =>
      refs := refs.insert cv.induct
    | .recInfo rv =>
      for ind in rv.all do
        refs := refs.insert ind
      for rule in rv.rules do
        refs := collectExprConsts rule.rhs refs
    | _ => pure ()

    let mut curVis := visited
    let mut curOrd := order
    for dep in refs.toList do
      let (v', o') ← visit dep curVis curOrd
      curVis := v'
      curOrd := o'
    return (curVis, curOrd.push n)
  let (_, ord) ← visit root {} #[]
  return ord

end SiliconIR.Lower
