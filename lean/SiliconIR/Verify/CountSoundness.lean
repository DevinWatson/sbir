/-
  SiliconIR.Verify.CountSoundness
  Mechanized soundness of deterministic d-DNNF / decision-DAG propositional
  model counting over finite Boolean assignments (cf. Fichte & Szeider
  arXiv:2610.36196v1).
  Init-only Lean 4.37; zero `sorry`, zero `ofReduceBool`, zero `native_decide`.
-/

import SiliconIR.Verify.CoverSoundness

namespace SiliconIR.Verify.Count

open SiliconIR.Verify.Cover

/-- Update a Boolean assignment at variable `v`. -/
def setVar (α : Nat → Bool) (v : Nat) (b : Bool) : Nat → Bool :=
  fun x => if x = v then b else α x

theorem setVar_self (α : Nat → Bool) (v : Nat) (b : Bool) :
    setVar α v b v = b := by
  simp [setVar]

theorem setVar_ne (α : Nat → Bool) (v w : Nat) (b : Bool) (h : w ≠ v) :
    setVar α v b w = α w := by
  simp [setVar, h]

/-- Enumerate all `2^|vs|` Boolean assignments over the variable list `vs`. -/
def allAssignsOn : List Nat → List (Nat → Bool)
  | [] => [fun _ => false]
  | v :: vs =>
    let rest := allAssignsOn vs
    rest.map (fun α => setVar α v false) ++ rest.map (fun α => setVar α v true)

/-- Count how many elements of `xs` satisfy Boolean predicate `p`. -/
def countTrue {α : Type} : List α → (α → Bool) → Nat
  | [], _ => 0
  | x :: xs, p => (if p x then 1 else 0) + countTrue xs p

theorem countTrue_append {α : Type} (xs ys : List α) (p : α → Bool) :
    countTrue (xs ++ ys) p = countTrue xs p + countTrue ys p := by
  induction xs with
  | nil => simp [countTrue]
  | cons x xs ih =>
    simp only [List.cons_append, countTrue, ih]
    omega

theorem countTrue_map {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) :
    countTrue (xs.map f) p = countTrue xs (fun x => p (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, countTrue, ih]

theorem countTrue_congr {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x, p x = q x) :
    countTrue xs p = countTrue xs q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [countTrue, h x, ih]

theorem countTrue_const_false {α : Type} (xs : List α) :
    countTrue xs (fun _ => false) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [countTrue, ih]

theorem countTrue_const_true {α : Type} (xs : List α) :
    countTrue xs (fun _ => true) = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    simp [countTrue, ih]
    omega

theorem allAssignsOn_length (vs : List Nat) :
    (allAssignsOn vs).length = 2 ^ vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [allAssignsOn, List.length_append, List.length_map, List.length_cons, ih,
      Nat.pow_succ]
    omega

/-- Semantic predicate depends only on variables listed in `vs`. -/
def DependsOnlyOn (p : (Nat → Bool) → Bool) (vs : List Nat) : Prop :=
  ∀ α β, (∀ v, v ∈ vs → α v = β v) → p α = p β

/-- Two variable lists have no variable in common. -/
def Disjoint (xs ys : List Nat) : Prop :=
  ∀ v, v ∈ xs → v ∉ ys

theorem dependsOnlyOn_pad_var {v : Nat} {vs : List Nat} {p : (Nat → Bool) → Bool}
    (hdep : DependsOnlyOn p vs) (hnot : v ∉ vs) (α : Nat → Bool) (b : Bool) :
    p (setVar α v b) = p α := by
  apply hdep
  intro w hw
  have hne : w ≠ v := fun heq => hnot (heq ▸ hw)
  exact setVar_ne α v w b hne

/-- Padding by an unused variable doubles the model count. -/
theorem countTrue_pad_var (v : Nat) (vs : List Nat) (p : (Nat → Bool) → Bool)
    (hdep : DependsOnlyOn p vs) (hnot : v ∉ vs) :
    countTrue (allAssignsOn (v :: vs)) p = 2 * countTrue (allAssignsOn vs) p := by
  simp only [allAssignsOn, countTrue_append, countTrue_map]
  have hF : countTrue (allAssignsOn vs) (fun α => p (setVar α v false)) =
      countTrue (allAssignsOn vs) p :=
    countTrue_congr _ _ _ (fun α => dependsOnlyOn_pad_var hdep hnot α false)
  have hT : countTrue (allAssignsOn vs) (fun α => p (setVar α v true)) =
      countTrue (allAssignsOn vs) p :=
    countTrue_congr _ _ _ (fun α => dependsOnlyOn_pad_var hdep hnot α true)
  rw [hF, hT]
  omega

/-- Padding by a list of unused variables multiplies the model count by `2^|extra|`. -/
theorem countTrue_pad_list (extra vs : List Nat) (p : (Nat → Bool) → Bool)
    (hdep : DependsOnlyOn p vs) (hdisj : Disjoint extra vs) :
    countTrue (allAssignsOn (extra ++ vs)) p =
      2 ^ extra.length * countTrue (allAssignsOn vs) p := by
  induction extra with
  | nil => simp
  | cons v rest ih =>
    simp only [List.cons_append, allAssignsOn, countTrue_append, countTrue_map,
      List.length_cons, Nat.pow_succ]
    have hvnot : v ∉ vs := hdisj v (List.Mem.head _)
    have hdisj' : Disjoint rest vs := fun w hw => hdisj w (List.Mem.tail _ hw)
    have hF : countTrue (allAssignsOn (rest ++ vs)) (fun α => p (setVar α v false)) =
        countTrue (allAssignsOn (rest ++ vs)) p :=
      countTrue_congr _ _ _ (fun α => dependsOnlyOn_pad_var hdep hvnot α false)
    have hT : countTrue (allAssignsOn (rest ++ vs)) (fun α => p (setVar α v true)) =
        countTrue (allAssignsOn (rest ++ vs)) p :=
      countTrue_congr _ _ _ (fun α => dependsOnlyOn_pad_var hdep hvnot α true)
    rw [hF, hT, ih hdisj']
    rw [Nat.mul_right_comm (2 ^ rest.length) 2, Nat.mul_two]

/-- Decomposable AND theorem: if `p` depends only on `vs1`, `q` depends only on `vs2`,
    and `vs1` and `vs2` are disjoint, then the model count of `p ∧ q` over `vs1 ++ vs2`
    is the product of the individual model counts. -/
theorem countTrue_and_disjoint (vs1 vs2 : List Nat) (p q : (Nat → Bool) → Bool)
    (hp : DependsOnlyOn p vs1) (hq : DependsOnlyOn q vs2) (hdisj : Disjoint vs1 vs2) :
    countTrue (allAssignsOn (vs1 ++ vs2)) (fun α => p α && q α) =
      countTrue (allAssignsOn vs1) p * countTrue (allAssignsOn vs2) q := by
  induction vs1 generalizing p with
  | nil =>
    simp only [List.nil_append, allAssignsOn, countTrue]
    have hconst : ∀ α, p α = p (fun _ => false) := fun α =>
      hp α (fun _ => false) (fun _ hmem => by cases hmem)
    cases h0 : p (fun _ => false)
    · have hzero : countTrue (allAssignsOn vs2) (fun α => p α && q α) = 0 := by
        rw [countTrue_congr _ _ (fun _ => false) (fun α => by rw [hconst α, h0]; rfl)]
        exact countTrue_const_false _
      simp [hzero]
    · have hsame : countTrue (allAssignsOn vs2) (fun α => p α && q α) =
          countTrue (allAssignsOn vs2) q :=
        countTrue_congr _ _ _ (fun α => by rw [hconst α, h0]; rfl)
      simp [hsame]
  | cons v rest ih =>
    simp only [List.cons_append, allAssignsOn, countTrue_append, countTrue_map]
    have hvnot : v ∉ vs2 := hdisj v (List.Mem.head _)
    have hdisj' : Disjoint rest vs2 := fun w hw => hdisj w (List.Mem.tail _ hw)
    have hdepF : DependsOnlyOn (fun α => p (setVar α v false)) rest := by
      intro α β hagree
      apply hp
      intro w hw
      cases hw with
      | head => simp [setVar]
      | tail _ htl =>
        by_cases hweq : w = v
        · subst hweq; simp [setVar]
        · simp [setVar, hweq, hagree w htl]
    have hdepT : DependsOnlyOn (fun α => p (setVar α v true)) rest := by
      intro α β hagree
      apply hp
      intro w hw
      cases hw with
      | head => simp [setVar]
      | tail _ htl =>
        by_cases hweq : w = v
        · subst hweq; simp [setVar]
        · simp [setVar, hweq, hagree w htl]
    have hF : countTrue (allAssignsOn (rest ++ vs2))
        (fun α => p (setVar α v false) && q (setVar α v false)) =
        countTrue (allAssignsOn (rest ++ vs2)) (fun α => p (setVar α v false) && q α) :=
      countTrue_congr _ _ _ (fun α => by rw [dependsOnlyOn_pad_var hq hvnot α false])
    have hT : countTrue (allAssignsOn (rest ++ vs2))
        (fun α => p (setVar α v true) && q (setVar α v true)) =
        countTrue (allAssignsOn (rest ++ vs2)) (fun α => p (setVar α v true) && q α) :=
      countTrue_congr _ _ _ (fun α => by rw [dependsOnlyOn_pad_var hq hvnot α true])
    rw [hF, hT, ih _ hdepF hdisj', ih _ hdepT hdisj', Nat.add_mul]

/-- Deterministic decision-OR theorem: for `(x ∧ p) ∨ (¬x ∧ q)` with `x ∉ vs`,
    the model count over `x :: vs` is the sum of the model counts of `p` and `q`. -/
theorem countTrue_decOr (x : Nat) (vs : List Nat) (p q : (Nat → Bool) → Bool)
    (hp : DependsOnlyOn p vs) (hq : DependsOnlyOn q vs) (hx : x ∉ vs) :
    countTrue (allAssignsOn (x :: vs))
      (fun α => (α x && p α) || (!(α x) && q α)) =
      countTrue (allAssignsOn vs) p + countTrue (allAssignsOn vs) q := by
  simp only [allAssignsOn, countTrue_append, countTrue_map]
  have hF : countTrue (allAssignsOn vs)
      (fun α => (setVar α x false x && p (setVar α x false)) ||
        (!(setVar α x false x) && q (setVar α x false))) =
      countTrue (allAssignsOn vs) q := by
    apply countTrue_congr
    intro α
    simp [setVar_self, dependsOnlyOn_pad_var hq hx α false]
  have hT : countTrue (allAssignsOn vs)
      (fun α => (setVar α x true x && p (setVar α x true)) ||
        (!(setVar α x true x) && q (setVar α x true))) =
      countTrue (allAssignsOn vs) p := by
    apply countTrue_congr
    intro α
    simp [setVar_self, dependsOnlyOn_pad_var hp hx α true]
  rw [hF, hT, Nat.add_comm]

-- ============================================================================
-- Deterministic Smooth d-DNNF / Decision-DAG Syntax, Semantics & Soundness
-- ============================================================================

/-- Deterministic d-DNNF / decision-DAG circuit with explicit smoothing (`pad`). -/
inductive DDnnf where
  | tt : DDnnf
  | ff : DDnnf
  | lit : Nat → Bool → DDnnf
  | pad : Nat → DDnnf → DDnnf
  | and : DDnnf → DDnnf → DDnnf
  | decOr : Nat → DDnnf → DDnnf → DDnnf
  deriving Repr, BEq, DecidableEq

/-- Evaluate a d-DNNF circuit under assignment `α`. -/
def DDnnf.eval (α : Nat → Bool) : DDnnf → Bool
  | .tt => true
  | .ff => false
  | .lit v pol => if pol then α v else !(α v)
  | .pad _ d => d.eval α
  | .and a b => a.eval α && b.eval α
  | .decOr x p n => (α x && p.eval α) || (!(α x) && n.eval α)

/-- Variable scope of a d-DNNF circuit. -/
def DDnnf.vars : DDnnf → List Nat
  | .tt => []
  | .ff => []
  | .lit v _ => [v]
  | .pad v d => v :: d.vars
  | .and a b => a.vars ++ b.vars
  | .decOr x p _ => x :: p.vars

/-- Structural well-formedness: decomposable ANDs, disjoint padding, and
    deterministic smooth decision-ORs. -/
def DDnnf.wf : DDnnf → Prop
  | .tt => True
  | .ff => True
  | .lit _ _ => True
  | .pad v d => v ∉ d.vars ∧ d.wf
  | .and a b => Disjoint a.vars b.vars ∧ a.wf ∧ b.wf
  | .decOr x p n => x ∉ p.vars ∧ p.vars = n.vars ∧ p.wf ∧ n.wf

/-- Bottom-up linear-time exact model counter on a d-DNNF circuit. -/
def DDnnf.count : DDnnf → Nat
  | .tt => 1
  | .ff => 0
  | .lit _ _ => 1
  | .pad _ d => 2 * d.count
  | .and a b => a.count * b.count
  | .decOr _ p n => p.count + n.count

theorem DDnnf.dependsOnlyOn_vars (d : DDnnf) (hwf : d.wf) :
    DependsOnlyOn (fun α => d.eval α) d.vars := by
  induction d with
  | tt => intro _ _ _; rfl
  | ff => intro _ _ _; rfl
  | lit v pol =>
    intro α β h
    have hv : α v = β v := h v (List.Mem.head _)
    simp [DDnnf.eval, hv]
  | pad v d ih =>
    intro α β h
    apply ih hwf.2
    intro w hw
    exact h w (List.Mem.tail _ hw)
  | and a b iha ihb =>
    intro α β h
    have ha : a.eval α = a.eval β :=
      iha hwf.2.1 α β (fun w hw => h w (List.mem_append_left _ hw))
    have hb : b.eval α = b.eval β :=
      ihb hwf.2.2 α β (fun w hw => h w (List.mem_append_right _ hw))
    simp [DDnnf.eval, ha, hb]
  | decOr x p n ihp ihn =>
    intro α β h
    have hx : α x = β x := h x (List.Mem.head _)
    have hp : p.eval α = p.eval β :=
      ihp hwf.2.2.1 α β (fun w hw => h w (List.Mem.tail _ hw))
    have hn : n.eval α = n.eval β :=
      ihn hwf.2.2.2 α β (fun w hw => h w (List.Mem.tail _ (hwf.2.1 ▸ hw)))
    simp [DDnnf.eval, hx, hp, hn]

/-- Main Model-Counting Soundness Theorem:
    For any well-formed d-DNNF circuit `d`, `d.count` equals the exact number of
    satisfying assignments of `d` over `d.vars`. -/
theorem ddnnfCount_sound (d : DDnnf) (hwf : d.wf) :
    d.count = countTrue (allAssignsOn d.vars) (fun α => d.eval α) := by
  induction d with
  | tt => rfl
  | ff => rfl
  | lit v pol =>
    cases pol <;> simp [DDnnf.count, DDnnf.vars, DDnnf.eval, allAssignsOn, countTrue, setVar]
  | pad v d ih =>
    have hdep := DDnnf.dependsOnlyOn_vars d hwf.2
    simp only [DDnnf.count, DDnnf.vars, DDnnf.eval]
    rw [countTrue_pad_var v d.vars _ hdep hwf.1, ih hwf.2]
  | and a b iha ihb =>
    have hdepA := DDnnf.dependsOnlyOn_vars a hwf.2.1
    have hdepB := DDnnf.dependsOnlyOn_vars b hwf.2.2
    simp only [DDnnf.count, DDnnf.vars, DDnnf.eval]
    rw [countTrue_and_disjoint a.vars b.vars _ _ hdepA hdepB hwf.1,
      iha hwf.2.1, ihb hwf.2.2]
  | decOr x p n ihp ihn =>
    have hdepP := DDnnf.dependsOnlyOn_vars p hwf.2.2.1
    have hdepN' := DDnnf.dependsOnlyOn_vars n hwf.2.2.2
    have hdepN : DependsOnlyOn (fun α => n.eval α) p.vars := by
      rw [hwf.2.1]; exact hdepN'
    simp only [DDnnf.count, DDnnf.vars, DDnnf.eval]
    rw [countTrue_decOr x p.vars _ _ hdepP hdepN hwf.1]
    have hne : countTrue (allAssignsOn p.vars) (fun α => n.eval α) = n.count := by
      rw [hwf.2.1, ← ihn hwf.2.2.2]
    rw [← ihp hwf.2.2.1, hne]

/-- End-to-End Certified CNF Model-Counting Soundness:
    If `d` is well-formed, semantically equivalent to CNF `f` on all assignments
    (both forward `f ⇒ d` and reverse `d ⇒ f`), and `extra` is disjoint from
    `d.vars`, then `2^|extra| * d.count` equals the exact model count of `f`
    over `extra ++ d.vars`. -/
theorem cnf_model_count_sound (f : Cnf) (d : DDnnf) (extra : List Nat)
    (hwf : d.wf)
    (hequiv : ∀ α, evalCnf α f = d.eval α)
    (hdisj : Disjoint extra d.vars) :
    2 ^ extra.length * d.count =
      countTrue (allAssignsOn (extra ++ d.vars)) (fun α => evalCnf α f) := by
  have hcongr : countTrue (allAssignsOn (extra ++ d.vars)) (fun α => evalCnf α f) =
      countTrue (allAssignsOn (extra ++ d.vars)) (fun α => d.eval α) :=
    countTrue_congr _ _ _ hequiv
  rw [hcongr, countTrue_pad_list extra d.vars _ (DDnnf.dependsOnlyOn_vars d hwf) hdisj,
    ← ddnnfCount_sound d hwf]

end SiliconIR.Verify.Count
