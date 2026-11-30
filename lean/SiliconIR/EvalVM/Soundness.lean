/-
  SiliconIR.EvalVM.Soundness
  Kernel-checked reflection & soundness theorems linking `SBIR_EXACT_VM_V1`
  evaluation (`evalVM`) directly to exact mathematical statements over `Int`,
  `BitString`, and `Q` (via `DyadicBall.Contains`), paired with a kernel-checked
  `Nonempty` non-vacuity witness for the semantic environment precondition.
  Zero `sorry`, zero `Lean.ofReduceBool`.
-/

import SiliconIR.EvalVM.Spec

namespace SiliconIR.EvalVM

/-- Semantic interpretation of a `VmEnv`: maps each dyadic constant slot to a real/rational
    value `q : Q` certified to lie inside that dyadic ball. -/
structure SemEnv where
  dyadics : Array Q

/-- Context well-formedness predicate: every dyadic constant ball in `env` truly contains
    its mathematical target in `sem`. -/
def VmEnvOk (env : VmEnv) (sem : SemEnv) : Prop :=
  env.dyadics.size = sem.dyadics.size ∧
  ∀ (i : Nat) (h1 : i < env.dyadics.size) (h2 : i < sem.dyadics.size),
    (env.dyadics[i]'h1).Contains (sem.dyadics[i]'h2)

/-- Non-vacuity witness (required by `spec/THREAT_MODEL.md` §4):
    proves `VmEnvOk` is inhabited by a concrete non-empty environment! -/
theorem vmEnvOk_nonempty : Nonempty { p : VmEnv × SemEnv // VmEnvOk p.1 p.2 } := by
  let b : DyadicBall := ⟨1, 0, 0, 0⟩
  let q : Q := Q.ofInt 1
  have hcont : b.Contains q := by
    constructor <;> (unfold Q.le; decide)
  refine ⟨⟨({ dyadics := #[b] }, { dyadics := #[q] }), rfl, ?_⟩⟩
  intro i h1 h2
  have hi : i = 0 := by simp at h1; omega
  subst hi
  exact hcont

/-- Structured expression AST over exact binary/dyadic primitives that lowers
    deterministically to `SBIR_EXACT_VM_V1` bytecode and admits a direct reflection theorem. -/
inductive DyExpr where
  | const (idx : Nat)
  | neg (e : DyExpr)
  | add (a b : DyExpr)
  | sub (a b : DyExpr)
  | mul (a b : DyExpr)
  | sqr (e : DyExpr)
  deriving Repr

/-- Exact mathematical evaluation of a `DyExpr` in `Q`. -/
def DyExpr.evalQ (sem : SemEnv) : DyExpr → Option Q
  | .const i => sem.dyadics[i]?
  | .neg e => (e.evalQ sem).map Q.neg
  | .add a b => do
    let qa ← a.evalQ sem
    let qb ← b.evalQ sem
    pure (qa.add qb)
  | .sub a b => do
    let qa ← a.evalQ sem
    let qb ← b.evalQ sem
    pure (qa.sub qb)
  | .mul a b => do
    let qa ← a.evalQ sem
    let qb ← b.evalQ sem
    pure (qa.mul qb)
  | .sqr e => do
    let qa ← e.evalQ sem
    pure (qa.mul qa)

/-- Exact interval evaluation of a `DyExpr` in `DyadicBall`. -/
def DyExpr.evalBall (env : VmEnv) : DyExpr → Option DyadicBall
  | .const i => env.dyadics[i]?
  | .neg e => (e.evalBall env).map DyadicBall.neg
  | .add a b => do
    let ba ← a.evalBall env
    let bb ← b.evalBall env
    pure (ba.add bb)
  | .sub a b => do
    let ba ← a.evalBall env
    let bb ← b.evalBall env
    pure (ba.sub bb)
  | .mul a b => do
    let ba ← a.evalBall env
    let bb ← b.evalBall env
    pure (ba.mul bb)
  | .sqr e => (e.evalBall env).map DyadicBall.sqr

/-- Core interval soundness theorem: for ANY `DyExpr`, if `VmEnvOk env sem`, then
    the computed `DyadicBall` contains the exact mathematical value in `Q`. -/
theorem DyExpr.evalBall_sound {env : VmEnv} {sem : SemEnv} (hok : VmEnvOk env sem) :
    ∀ (e : DyExpr) {b : DyadicBall} {q : Q},
      e.evalBall env = some b → e.evalQ sem = some q → b.Contains q := by
  intro e
  induction e with
  | const i =>
    intro b q hb hq
    simp only [evalBall, evalQ] at hb hq
    have h1 : i < env.dyadics.size := by
      by_cases hlt : i < env.dyadics.size
      · exact hlt
      · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hb
        cases hb
    have h2 : i < sem.dyadics.size := by rw [← hok.1]; exact h1
    rw [Array.getElem?_eq_getElem h1] at hb
    rw [Array.getElem?_eq_getElem h2] at hq
    cases hb; cases hq
    exact hok.2 i h1 h2
  | neg e ih =>
    intro b q hb hq
    simp only [evalBall, evalQ, Option.map] at hb hq
    cases hbe : e.evalBall env with
    | none => rw [hbe] at hb; cases hb
    | some b0 =>
      cases hqe : e.evalQ sem with
      | none => rw [hqe] at hq; cases hq
      | some q0 =>
        rw [hbe] at hb; rw [hqe] at hq
        cases hb; cases hq
        exact DyadicBall.neg_sound (ih hbe hqe)
  | add e1 e2 ih1 ih2 =>
    intro b q hb hq
    simp only [evalBall, evalQ, Bind.bind, Option.bind, Pure.pure] at hb hq
    cases hb1 : e1.evalBall env with
    | none => rw [hb1] at hb; cases hb
    | some b1 =>
      rw [hb1] at hb
      cases hb2 : e2.evalBall env with
      | none => rw [hb2] at hb; cases hb
      | some b2 =>
        rw [hb2] at hb
        cases hq1 : e1.evalQ sem with
        | none => rw [hq1] at hq; cases hq
        | some q1 =>
          rw [hq1] at hq
          cases hq2 : e2.evalQ sem with
          | none => rw [hq2] at hq; cases hq
          | some q2 =>
            rw [hq2] at hq
            cases hb; cases hq
            exact DyadicBall.add_sound (ih1 hb1 hq1) (ih2 hb2 hq2)
  | sub e1 e2 ih1 ih2 =>
    intro b q hb hq
    simp only [evalBall, evalQ, Bind.bind, Option.bind, Pure.pure] at hb hq
    cases hb1 : e1.evalBall env with
    | none => rw [hb1] at hb; cases hb
    | some b1 =>
      rw [hb1] at hb
      cases hb2 : e2.evalBall env with
      | none => rw [hb2] at hb; cases hb
      | some b2 =>
        rw [hb2] at hb
        cases hq1 : e1.evalQ sem with
        | none => rw [hq1] at hq; cases hq
        | some q1 =>
          rw [hq1] at hq
          cases hq2 : e2.evalQ sem with
          | none => rw [hq2] at hq; cases hq
          | some q2 =>
            rw [hq2] at hq
            cases hb; cases hq
            exact DyadicBall.sub_sound (ih1 hb1 hq1) (ih2 hb2 hq2)
  | mul e1 e2 ih1 ih2 =>
    intro b q hb hq
    simp only [evalBall, evalQ, Bind.bind, Option.bind, Pure.pure] at hb hq
    cases hb1 : e1.evalBall env with
    | none => rw [hb1] at hb; cases hb
    | some b1 =>
      rw [hb1] at hb
      cases hb2 : e2.evalBall env with
      | none => rw [hb2] at hb; cases hb
      | some b2 =>
        rw [hb2] at hb
        cases hq1 : e1.evalQ sem with
        | none => rw [hq1] at hq; cases hq
        | some q1 =>
          rw [hq1] at hq
          cases hq2 : e2.evalQ sem with
          | none => rw [hq2] at hq; cases hq
          | some q2 =>
            rw [hq2] at hq
            cases hb; cases hq
            exact DyadicBall.mul_sound (ih1 hb1 hq1) (ih2 hb2 hq2)
  | sqr e ih =>
    intro b q hb hq
    simp only [evalBall, evalQ, Option.map, Bind.bind, Option.bind, Pure.pure] at hb hq
    cases hbe : e.evalBall env with
    | none => rw [hbe] at hb; cases hb
    | some b0 =>
      cases hqe : e.evalQ sem with
      | none => rw [hqe] at hq; cases hq
      | some q0 =>
        rw [hbe] at hb; rw [hqe] at hq
        cases hb; cases hq
        exact DyadicBall.sqr_sound (ih hbe hqe)

/-- Compile a `DyExpr` to SSA `VmOp` instructions starting at register `base`,
    returning `(emitted_ops, result_reg)`. -/
def DyExpr.compile (base : Nat) : DyExpr → List VmOp × Nat
  | .const i => ([.loadDyadic i], base)
  | .neg e =>
    let (ops, r) := e.compile base
    (ops ++ [.dyNeg r], r + 1)
  | .add a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.dyAdd rA rB], rB + 1)
  | .sub a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.dySub rA rB], rB + 1)
  | .mul a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.dyMul rA rB], rB + 1)
  | .sqr e =>
    let (ops, r) := e.compile base
    (ops ++ [.dySqr r], r + 1)

/-- Certified proposition fragment lowered directly to `SBIR_EXACT_VM_V1`:
    - `dyLt a b`: exact rational inequality `evalQ a < evalQ b`
    - `dyLe a b`: exact rational inequality `evalQ a ≤ evalQ b`
    - `dyPos a`: exact rational strict positivity `0 < evalQ a`
    - `bvClmulEq a b expected`: exact bit-string carry-less product identity
    - `and p1 p2`: conjunction -/
inductive CertGoal where
  | dyLt (a b : DyExpr)
  | dyLe (a b : DyExpr)
  | dyPos (a : DyExpr)
  | bvClmulEq (a b expected : BitString)
  | and (p1 p2 : CertGoal)
  deriving Repr

/-- Exact mathematical truth of a `CertGoal`. -/
def CertGoal.Holds (sem : SemEnv) : CertGoal → Prop
  | .dyLt a b =>
    ∃ qa qb, a.evalQ sem = some qa ∧ b.evalQ sem = some qb ∧ Q.lt qa qb
  | .dyLe a b =>
    ∃ qa qb, a.evalQ sem = some qa ∧ b.evalQ sem = some qb ∧ Q.le qa qb
  | .dyPos a =>
    ∃ qa, a.evalQ sem = some qa ∧ Q.lt (Q.ofInt 0) qa
  | .bvClmulEq a b expected =>
    a.clmulMod b = some expected
  | .and p1 p2 =>
    p1.Holds sem ∧ p2.Holds sem

/-- Pure binary checker inside Lean's reflection kernel (no floats, no `ofReduceBool`). -/
def CertGoal.check (env : VmEnv) : CertGoal → Bool
  | .dyLt a b =>
    match a.evalBall env, b.evalBall env with
    | some ba, some bb => ba.strictlyLt bb
    | _, _ => false
  | .dyLe a b =>
    match a.evalBall env, b.evalBall env with
    | some ba, some bb => ba.certifiedLe bb
    | _, _ => false
  | .dyPos a =>
    match a.evalBall env with
    | some ba => ba.strictlyPos
    | none => false
  | .bvClmulEq a b expected =>
    decide (a.clmulMod b = some expected)
  | .and p1 p2 =>
    p1.check env && p2.check env

private theorem evalBall_some_implies_evalQ_some {env : VmEnv} {sem : SemEnv}
    (hok : VmEnvOk env sem) :
    ∀ (e : DyExpr) {b : DyadicBall}, e.evalBall env = some b → ∃ q, e.evalQ sem = some q := by
  intro e
  induction e with
  | const i =>
    intro b hb
    simp only [DyExpr.evalBall, DyExpr.evalQ] at hb ⊢
    have h1 : i < env.dyadics.size := by
      by_cases hlt : i < env.dyadics.size
      · exact hlt
      · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hb; cases hb
    have h2 : i < sem.dyadics.size := by rw [← hok.1]; exact h1
    exact ⟨sem.dyadics[i]'h2, Array.getElem?_eq_getElem h2⟩
  | neg e ih =>
    intro b hb
    simp only [DyExpr.evalBall, DyExpr.evalQ, Option.map] at hb ⊢
    cases hbe : e.evalBall env with
    | none => rw [hbe] at hb; cases hb
    | some b0 =>
      rcases ih hbe with ⟨q0, hq0⟩
      rw [hq0]; exact ⟨q0.neg, rfl⟩
  | add e1 e2 ih1 ih2 =>
    intro b hb
    simp only [DyExpr.evalBall, DyExpr.evalQ, Bind.bind, Option.bind, Pure.pure] at hb ⊢
    cases hb1 : e1.evalBall env with
    | none => rw [hb1] at hb; cases hb
    | some b1 =>
      rw [hb1] at hb
      cases hb2 : e2.evalBall env with
      | none => rw [hb2] at hb; cases hb
      | some b2 =>
        rcases ih1 hb1 with ⟨q1, hq1⟩
        rcases ih2 hb2 with ⟨q2, hq2⟩
        rw [hq1, hq2]; exact ⟨q1.add q2, rfl⟩
  | sub e1 e2 ih1 ih2 =>
    intro b hb
    simp only [DyExpr.evalBall, DyExpr.evalQ, Bind.bind, Option.bind, Pure.pure] at hb ⊢
    cases hb1 : e1.evalBall env with
    | none => rw [hb1] at hb; cases hb
    | some b1 =>
      rw [hb1] at hb
      cases hb2 : e2.evalBall env with
      | none => rw [hb2] at hb; cases hb
      | some b2 =>
        rcases ih1 hb1 with ⟨q1, hq1⟩
        rcases ih2 hb2 with ⟨q2, hq2⟩
        rw [hq1, hq2]; exact ⟨q1.sub q2, rfl⟩
  | mul e1 e2 ih1 ih2 =>
    intro b hb
    simp only [DyExpr.evalBall, DyExpr.evalQ, Bind.bind, Option.bind, Pure.pure] at hb ⊢
    cases hb1 : e1.evalBall env with
    | none => rw [hb1] at hb; cases hb
    | some b1 =>
      rw [hb1] at hb
      cases hb2 : e2.evalBall env with
      | none => rw [hb2] at hb; cases hb
      | some b2 =>
        rcases ih1 hb1 with ⟨q1, hq1⟩
        rcases ih2 hb2 with ⟨q2, hq2⟩
        rw [hq1, hq2]; exact ⟨q1.mul q2, rfl⟩
  | sqr e ih =>
    intro b hb
    simp only [DyExpr.evalBall, DyExpr.evalQ, Option.map, Bind.bind, Option.bind, Pure.pure] at hb ⊢
    cases hbe : e.evalBall env with
    | none => rw [hbe] at hb; cases hb
    | some b0 =>
      rcases ih hbe with ⟨q0, hq0⟩
      rw [hq0]; exact ⟨q0.mul q0, rfl⟩

/-- Master Reflection Soundness Theorem:
    Whenever the exact binary checker `g.check env` returns `true` under a valid
    dyadic environment `VmEnvOk env sem`, the mathematical statement `g.Holds sem` holds.
    Uses ZERO `Lean.ofReduceBool` and ZERO `sorry`! -/
theorem CertGoal.check_sound {env : VmEnv} {sem : SemEnv} (hok : VmEnvOk env sem) :
    ∀ (g : CertGoal), g.check env = true → g.Holds sem := by
  intro g
  induction g with
  | dyLt a b =>
    intro h
    simp only [CertGoal.check] at h
    cases ha : a.evalBall env with
    | none => rw [ha] at h; cases h
    | some ba =>
      rw [ha] at h
      cases hb : b.evalBall env with
      | none => rw [hb] at h; cases h
      | some bb =>
        rw [hb] at h
        rcases evalBall_some_implies_evalQ_some hok a ha with ⟨qa, hqa⟩
        rcases evalBall_some_implies_evalQ_some hok b hb with ⟨qb, hqb⟩
        have hca := DyExpr.evalBall_sound hok a ha hqa
        have hcb := DyExpr.evalBall_sound hok b hb hqb
        exact ⟨qa, qb, hqa, hqb, DyadicBall.strictlyLt_sound h hca hcb⟩
  | dyLe a b =>
    intro h
    simp only [CertGoal.check] at h
    cases ha : a.evalBall env with
    | none => rw [ha] at h; cases h
    | some ba =>
      rw [ha] at h
      cases hb : b.evalBall env with
      | none => rw [hb] at h; cases h
      | some bb =>
        rw [hb] at h
        rcases evalBall_some_implies_evalQ_some hok a ha with ⟨qa, hqa⟩
        rcases evalBall_some_implies_evalQ_some hok b hb with ⟨qb, hqb⟩
        have hca := DyExpr.evalBall_sound hok a ha hqa
        have hcb := DyExpr.evalBall_sound hok b hb hqb
        exact ⟨qa, qb, hqa, hqb, DyadicBall.certifiedLe_sound h hca hcb⟩
  | dyPos a =>
    intro h
    simp only [CertGoal.check] at h
    cases ha : a.evalBall env with
    | none => rw [ha] at h; cases h
    | some ba =>
      rw [ha] at h
      rcases evalBall_some_implies_evalQ_some hok a ha with ⟨qa, hqa⟩
      have hca := DyExpr.evalBall_sound hok a ha hqa
      exact ⟨qa, hqa, DyadicBall.strictlyPos_sound h hca⟩
  | bvClmulEq a b expected =>
    intro h
    simp only [CertGoal.check, CertGoal.Holds] at h ⊢
    exact of_decide_eq_true h
  | and p1 p2 ih1 ih2 =>
    intro h
    simp only [CertGoal.check, Bool.and_eq_true] at h
    exact ⟨ih1 h.1, ih2 h.2⟩

/-! ### Compiler & `evalVM` Operational Soundness -/

theorem evalLoop_mono_fuel (env : VmEnv) :
    ∀ (prog : List VmOp) (f1 f2 : Nat) (regs out : Array VmVal),
      f1 ≤ f2 → evalLoop env prog f1 regs = some out → evalLoop env prog f2 regs = some out
  | [], _, _, _, _, _, h => by
    simp only [evalLoop] at h ⊢; exact h
  | op :: rest, 0, _, _, _, _, h => by
    simp [evalLoop] at h
  | op :: rest, f1' + 1, f2' + 1, regs, out, hle, h => by
    simp only [evalLoop] at h ⊢
    cases hstep : stepOp env regs op with
    | none => rw [hstep] at h; cases h
    | some v =>
      rw [hstep] at h
      exact evalLoop_mono_fuel env rest f1' f2' (regs.push v) out (by omega) h
  | op :: rest, _ + 1, 0, _, _, hle, _ => by omega

theorem evalLoop_append (env : VmEnv) :
    ∀ (p1 p2 : List VmOp) (f2 : Nat) (regs regs1 : Array VmVal),
      evalLoop env p1 p1.length regs = some regs1 →
      evalLoop env (p1 ++ p2) (p1.length + f2) regs = evalLoop env p2 f2 regs1
  | [], p2, f2, regs, regs1, h1 => by
    simp only [evalLoop, List.nil_append, List.length_nil, Nat.zero_add] at h1 ⊢
    cases h1; rfl
  | op :: rest, p2, f2, regs, regs1, h1 => by
    simp only [List.cons_append, List.length_cons]
    have hsucc : rest.length + (1 + f2) = (rest.length + f2) + 1 := by omega
    rw [Nat.add_assoc]
    rw [hsucc]
    simp only [evalLoop, List.length_cons] at h1 ⊢
    cases hstep : stepOp env regs op with
    | none => rw [hstep] at h1; cases h1
    | some v =>
      rw [hstep] at h1
      exact evalLoop_append env rest p2 f2 (regs.push v) regs1 h1

theorem evalLoop_none_of_lt_length (env : VmEnv) :
    ∀ (prog : List VmOp) (fuel : Nat) (regs : Array VmVal),
      fuel < prog.length → evalLoop env prog fuel regs = none
  | [], fuel, _, hlt => by simp at hlt
  | _ :: _, 0, _, _ => rfl
  | op :: rest, fuel' + 1, regs, hlt => by
    simp only [evalLoop]
    cases hstep : stepOp env regs op with
    | none => rfl
    | some v => exact evalLoop_none_of_lt_length env rest fuel' (regs.push v) (by simp at hlt; omega)

theorem evalLoop_eq_of_ge_length (env : VmEnv) :
    ∀ (prog : List VmOp) (f1 f2 : Nat) (regs : Array VmVal),
      prog.length ≤ f1 → prog.length ≤ f2 →
      evalLoop env prog f1 regs = evalLoop env prog f2 regs
  | [], _, _, _, _, _ => rfl
  | _ :: _, 0, _, _, h1, _ => by simp at h1
  | _ :: _, _, 0, _, _, h2 => by simp at h2
  | op :: rest, f1' + 1, f2' + 1, regs, h1, h2 => by
    simp only [evalLoop]
    cases stepOp env regs op with
    | none => rfl
    | some v => exact evalLoop_eq_of_ge_length env rest f1' f2' (regs.push v) (by simp at h1; omega) (by simp at h2; omega)

private theorem array_push_getElem?_lt {α : Type _} (arr : Array α) (x : α) (i : Nat) (hi : i < arr.size) :
    (arr.push x)[i]? = arr[i]? := by
  have hi2 : i < (arr.push x).size := by simp; omega
  rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi2, Array.getElem_push_lt hi]

private theorem array_push_getElem?_eq {α : Type _} (arr : Array α) (x : α) :
    (arr.push x)[arr.size]? = some x := by
  have hi : arr.size < (arr.push x).size := by simp
  rw [Array.getElem?_eq_getElem hi, Array.getElem_push_eq]

private theorem DyExpr.compile_base_le (e : DyExpr) :
    ∀ base, base ≤ (e.compile base).2 := by
  induction e with
  | const _ => intro base; simp [DyExpr.compile]
  | neg e ih => intro base; simp only [DyExpr.compile]; have := ih base; omega
  | sqr e ih => intro base; simp only [DyExpr.compile]; have := ih base; omega
  | add a b iha ihb =>
    intro base; simp only [DyExpr.compile]
    have ha := iha base
    have hb := ihb ((a.compile base).2 + 1)
    omega
  | sub a b iha ihb =>
    intro base; simp only [DyExpr.compile]
    have ha := iha base
    have hb := ihb ((a.compile base).2 + 1)
    omega
  | mul a b iha ihb =>
    intro base; simp only [DyExpr.compile]
    have ha := iha base
    have hb := ihb ((a.compile base).2 + 1)
    omega

private theorem evalLoop_compile_aux (env : VmEnv) :
    ∀ (e : DyExpr) (regs : Array VmVal) (b : DyadicBall),
      e.evalBall env = some b →
      ∃ regs',
        evalLoop env (e.compile regs.size).1 (e.compile regs.size).1.length regs = some regs' ∧
        regs'.size = (e.compile regs.size).2 + 1 ∧
        regs'[(e.compile regs.size).2]? = some (.dyadic b) ∧
        (∀ i, i < regs.size → regs'[i]? = regs[i]?) := by
  intro e
  induction e with
  | const idx =>
    intro regs b hb
    simp only [DyExpr.evalBall] at hb
    simp only [DyExpr.compile, List.length_singleton, evalLoop]
    simp only [stepOp, Option.map]
    rw [hb]
    refine ⟨regs.push (.dyadic b), rfl, by simp, array_push_getElem?_eq regs (.dyadic b), ?_⟩
    intro i hi
    exact array_push_getElem?_lt regs (.dyadic b) i hi
  | neg e ih =>
    intro regs b hb
    simp only [DyExpr.evalBall, Option.map] at hb
    cases hbe : e.evalBall env with
    | none => rw [hbe] at hb; cases hb
    | some b0 =>
      rw [hbe] at hb; cases hb
      obtain ⟨regs1, hloop1, hsize1, hget1, hpres1⟩ := ih regs b0 hbe
      simp only [DyExpr.compile]
      have hlen : ((e.compile regs.size).1 ++ [VmOp.dyNeg (e.compile regs.size).2]).length =
          (e.compile regs.size).1.length + 1 := by simp
      rw [hlen, evalLoop_append env (e.compile regs.size).1 [VmOp.dyNeg (e.compile regs.size).2] 1 regs regs1 hloop1]
      simp only [evalLoop, stepOp, hget1]
      refine ⟨regs1.push (.dyadic b0.neg), rfl, by simp [hsize1], ?_, ?_⟩
      · rw [← hsize1]; exact array_push_getElem?_eq regs1 (.dyadic b0.neg)
      · intro i hi
        have hle := DyExpr.compile_base_le e regs.size
        have hi1 : i < regs1.size := by omega
        rw [array_push_getElem?_lt regs1 (.dyadic b0.neg) i hi1]
        exact hpres1 i hi
  | sqr e ih =>
    intro regs b hb
    simp only [DyExpr.evalBall, Option.map] at hb
    cases hbe : e.evalBall env with
    | none => rw [hbe] at hb; cases hb
    | some b0 =>
      rw [hbe] at hb; cases hb
      obtain ⟨regs1, hloop1, hsize1, hget1, hpres1⟩ := ih regs b0 hbe
      simp only [DyExpr.compile]
      have hlen : ((e.compile regs.size).1 ++ [VmOp.dySqr (e.compile regs.size).2]).length =
          (e.compile regs.size).1.length + 1 := by simp
      rw [hlen, evalLoop_append env (e.compile regs.size).1 [VmOp.dySqr (e.compile regs.size).2] 1 regs regs1 hloop1]
      simp only [evalLoop, stepOp, hget1]
      refine ⟨regs1.push (.dyadic b0.sqr), rfl, by simp [hsize1], ?_, ?_⟩
      · rw [← hsize1]; exact array_push_getElem?_eq regs1 (.dyadic b0.sqr)
      · intro i hi
        have hle := DyExpr.compile_base_le e regs.size
        have hi1 : i < regs1.size := by omega
        rw [array_push_getElem?_lt regs1 (.dyadic b0.sqr) i hi1]
        exact hpres1 i hi
  | add e1 e2 ih1 ih2 =>
    intro regs b hb
    simp only [DyExpr.evalBall, Bind.bind, Option.bind, Pure.pure] at hb
    cases hb1 : e1.evalBall env with
    | none => rw [hb1] at hb; cases hb
    | some b1 =>
      rw [hb1] at hb
      cases hb2 : e2.evalBall env with
      | none => rw [hb2] at hb; cases hb
      | some b2 =>
        rw [hb2] at hb; cases hb
        obtain ⟨regs1, hloop1, hsize1, hget1, hpres1⟩ := ih1 regs b1 hb1
        obtain ⟨regs2, hloop2, hsize2, hget2, hpres2⟩ := ih2 regs1 b2 hb2
        simp only [DyExpr.compile]
        rw [hsize1] at hloop2 hsize2 hget2 hpres2
        have hlen : ((e1.compile regs.size).1 ++ (e2.compile ((e1.compile regs.size).2 + 1)).1 ++
            [VmOp.dyAdd (e1.compile regs.size).2 (e2.compile ((e1.compile regs.size).2 + 1)).2]).length =
            (e1.compile regs.size).1.length +
            ((e2.compile ((e1.compile regs.size).2 + 1)).1.length + 1) := by
          simp [List.length_append]
        rw [hlen, List.append_assoc]
        rw [evalLoop_append env (e1.compile regs.size).1 _ _ regs regs1 hloop1]
        rw [evalLoop_append env (e2.compile ((e1.compile regs.size).2 + 1)).1 _ 1 regs1 regs2 hloop2]
        have hget1' : regs2[(e1.compile regs.size).2]? = some (.dyadic b1) := by
          rw [hpres2 (e1.compile regs.size).2 (by omega)]
          exact hget1
        simp only [evalLoop, stepOp, hget1', hget2]
        refine ⟨regs2.push (.dyadic (b1.add b2)), rfl, by simp [hsize2], ?_, ?_⟩
        · rw [← hsize2]; exact array_push_getElem?_eq regs2 (.dyadic (b1.add b2))
        · intro i hi
          have hle1 := DyExpr.compile_base_le e1 regs.size
          have hle2 := DyExpr.compile_base_le e2 ((e1.compile regs.size).2 + 1)
          have hi1 : i < (e1.compile regs.size).2 + 1 := by omega
          have hi2 : i < regs2.size := by omega
          rw [array_push_getElem?_lt regs2 (.dyadic (b1.add b2)) i hi2, hpres2 i hi1, hpres1 i hi]
  | sub e1 e2 ih1 ih2 =>
    intro regs b hb
    simp only [DyExpr.evalBall, Bind.bind, Option.bind, Pure.pure] at hb
    cases hb1 : e1.evalBall env with
    | none => rw [hb1] at hb; cases hb
    | some b1 =>
      rw [hb1] at hb
      cases hb2 : e2.evalBall env with
      | none => rw [hb2] at hb; cases hb
      | some b2 =>
        rw [hb2] at hb; cases hb
        obtain ⟨regs1, hloop1, hsize1, hget1, hpres1⟩ := ih1 regs b1 hb1
        obtain ⟨regs2, hloop2, hsize2, hget2, hpres2⟩ := ih2 regs1 b2 hb2
        simp only [DyExpr.compile]
        rw [hsize1] at hloop2 hsize2 hget2 hpres2
        have hlen : ((e1.compile regs.size).1 ++ (e2.compile ((e1.compile regs.size).2 + 1)).1 ++
            [VmOp.dySub (e1.compile regs.size).2 (e2.compile ((e1.compile regs.size).2 + 1)).2]).length =
            (e1.compile regs.size).1.length +
            ((e2.compile ((e1.compile regs.size).2 + 1)).1.length + 1) := by
          simp [List.length_append]
        rw [hlen, List.append_assoc]
        rw [evalLoop_append env (e1.compile regs.size).1 _ _ regs regs1 hloop1]
        rw [evalLoop_append env (e2.compile ((e1.compile regs.size).2 + 1)).1 _ 1 regs1 regs2 hloop2]
        have hget1' : regs2[(e1.compile regs.size).2]? = some (.dyadic b1) := by
          rw [hpres2 (e1.compile regs.size).2 (by omega)]
          exact hget1
        simp only [evalLoop, stepOp, hget1', hget2]
        refine ⟨regs2.push (.dyadic (b1.sub b2)), rfl, by simp [hsize2], ?_, ?_⟩
        · rw [← hsize2]; exact array_push_getElem?_eq regs2 (.dyadic (b1.sub b2))
        · intro i hi
          have hle1 := DyExpr.compile_base_le e1 regs.size
          have hle2 := DyExpr.compile_base_le e2 ((e1.compile regs.size).2 + 1)
          have hi1 : i < (e1.compile regs.size).2 + 1 := by omega
          have hi2 : i < regs2.size := by omega
          rw [array_push_getElem?_lt regs2 (.dyadic (b1.sub b2)) i hi2, hpres2 i hi1, hpres1 i hi]
  | mul e1 e2 ih1 ih2 =>
    intro regs b hb
    simp only [DyExpr.evalBall, Bind.bind, Option.bind, Pure.pure] at hb
    cases hb1 : e1.evalBall env with
    | none => rw [hb1] at hb; cases hb
    | some b1 =>
      rw [hb1] at hb
      cases hb2 : e2.evalBall env with
      | none => rw [hb2] at hb; cases hb
      | some b2 =>
        rw [hb2] at hb; cases hb
        obtain ⟨regs1, hloop1, hsize1, hget1, hpres1⟩ := ih1 regs b1 hb1
        obtain ⟨regs2, hloop2, hsize2, hget2, hpres2⟩ := ih2 regs1 b2 hb2
        simp only [DyExpr.compile]
        rw [hsize1] at hloop2 hsize2 hget2 hpres2
        have hlen : ((e1.compile regs.size).1 ++ (e2.compile ((e1.compile regs.size).2 + 1)).1 ++
            [VmOp.dyMul (e1.compile regs.size).2 (e2.compile ((e1.compile regs.size).2 + 1)).2]).length =
            (e1.compile regs.size).1.length +
            ((e2.compile ((e1.compile regs.size).2 + 1)).1.length + 1) := by
          simp [List.length_append]
        rw [hlen, List.append_assoc]
        rw [evalLoop_append env (e1.compile regs.size).1 _ _ regs regs1 hloop1]
        rw [evalLoop_append env (e2.compile ((e1.compile regs.size).2 + 1)).1 _ 1 regs1 regs2 hloop2]
        have hget1' : regs2[(e1.compile regs.size).2]? = some (.dyadic b1) := by
          rw [hpres2 (e1.compile regs.size).2 (by omega)]
          exact hget1
        simp only [evalLoop, stepOp, hget1', hget2]
        refine ⟨regs2.push (.dyadic (b1.mul b2)), rfl, by simp [hsize2], ?_, ?_⟩
        · rw [← hsize2]; exact array_push_getElem?_eq regs2 (.dyadic (b1.mul b2))
        · intro i hi
          have hle1 := DyExpr.compile_base_le e1 regs.size
          have hle2 := DyExpr.compile_base_le e2 ((e1.compile regs.size).2 + 1)
          have hi1 : i < (e1.compile regs.size).2 + 1 := by omega
          have hi2 : i < regs2.size := by omega
          rw [array_push_getElem?_lt regs2 (.dyadic (b1.mul b2)) i hi2, hpres2 i hi1, hpres1 i hi]

/-- Operational soundness of `DyExpr.compile` with respect to `evalVM`:
    evaluating the compiled SSA bytecode under sufficient fuel produces the exact
    `DyadicBall` computed by `DyExpr.evalBall`. -/
theorem DyExpr.compile_evalVM (env : VmEnv) (e : DyExpr) (b : DyadicBall) (fuel : Nat)
    (hb : e.evalBall env = some b) (hfuel : (e.compile 0).1.length ≤ fuel) :
    evalVM env (e.compile 0).1 fuel = some (.dyadic b) := by
  obtain ⟨regs', hloop, hsize, hget, _⟩ := evalLoop_compile_aux env e #[] b hb
  have hloop' := evalLoop_mono_fuel env (e.compile 0).1 (e.compile 0).1.length fuel #[] regs' hfuel hloop
  unfold evalVM
  rw [hloop']
  dsimp only
  have hback : regs'.back? = regs'[regs'.size - 1]? := by
    simp [Array.back?]
  rw [hback, hsize, Nat.add_sub_cancel]
  exact hget

/-- End-to-end `evalVM` soundness theorem: if `VmEnvOk env sem` and `e.evalBall env = some b`,
    then `evalVM` on `e.compile 0` returns `some (.dyadic b)` and `b.Contains q` for the
    exact mathematical value `q = e.evalQ sem`. -/
theorem DyExpr.evalVM_compile_sound {env : VmEnv} {sem : SemEnv} (hok : VmEnvOk env sem)
    (e : DyExpr) {b : DyadicBall} {q : Q} (fuel : Nat)
    (hb : e.evalBall env = some b) (hq : e.evalQ sem = some q)
    (hfuel : (e.compile 0).1.length ≤ fuel) :
    evalVM env (e.compile 0).1 fuel = some (.dyadic b) ∧ b.Contains q :=
  ⟨DyExpr.compile_evalVM env e b fuel hb hfuel, DyExpr.evalBall_sound hok e hb hq⟩

end SiliconIR.EvalVM
