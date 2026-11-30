/-
  SiliconIR.Verify.LevelSoundness
  Mechanized soundness of SBIR v1 universe-level equivalence (`levelEq`),
  matching `checker/sbir-core/src/level.rs` (exact IMax-parameter case splitting
  and canonical `MaxForm` normal forms).
  Init-only Lean 4.37; zero `sorry`, zero `ofReduceBool`, zero `native_decide`.
-/

namespace SiliconIR.Verify

/-- SBIR v1 universe level expressions (`LVL_ZERO`, `LVL_SUCC`, `LVL_MAX`, `LVL_IMAX`, `LVL_PARAM`). -/
inductive Level where
  | zero : Level
  | succ : Level → Level
  | max : Level → Level → Level
  | imax : Level → Level → Level
  | param : Nat → Level
  deriving Repr, BEq, DecidableEq

namespace Level

/-- Standard Lean / SBIR v1 semantic valuation of universe levels in `Nat`. -/
def eval (v : Nat → Nat) : Level → Nat
  | .zero => 0
  | .succ a => a.eval v + 1
  | .max a b => Nat.max (a.eval v) (b.eval v)
  | .imax a b => if b.eval v == 0 then 0 else Nat.max (a.eval v) (b.eval v)
  | .param p => v p

/-- Canonical pure-`Max` normal form `(constMin, params)` where `params` is sorted
    by `param_id` with unique keys, matching `MaxForm` in `level.rs`. -/
structure MaxForm where
  constMin : Nat
  params : List (Nat × Nat)
  deriving Repr, BEq, DecidableEq

namespace MaxForm

def evalParams (v : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (p, off) :: rest => Nat.max (v p + off) (evalParams v rest)

def eval (v : Nat → Nat) (f : MaxForm) : Nat :=
  Nat.max f.constMin (evalParams v f.params)

def zero : MaxForm := ⟨0, []⟩

def isIdenticallyZero (f : MaxForm) : Bool :=
  f.constMin == 0 && f.params.isEmpty

def succ (f : MaxForm) : MaxForm :=
  ⟨f.constMin + 1, f.params.map fun (p, off) => (p, off + 1)⟩

def mergeParams : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], ys => ys
  | xs, [] => xs
  | (p1, o1) :: xs, (p2, o2) :: ys =>
    if p1 < p2 then (p1, o1) :: mergeParams xs ((p2, o2) :: ys)
    else if p2 < p1 then (p2, o2) :: mergeParams ((p1, o1) :: xs) ys
    else (p1, Nat.max o1 o2) :: mergeParams xs ys

def maxWith (f g : MaxForm) : MaxForm :=
  ⟨Nat.max f.constMin g.constMin, mergeParams f.params g.params⟩

theorem eval_zero (v : Nat → Nat) : zero.eval v = 0 := rfl

theorem eval_eq_zero_of_isIdenticallyZero {f : MaxForm} {v : Nat → Nat}
    (h : f.isIdenticallyZero = true) : f.eval v = 0 := by
  unfold isIdenticallyZero at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨hc, hp⟩ := h
  unfold eval
  rw [hc, hp]
  rfl

theorem evalParams_succ (v : Nat → Nat) :
    ∀ (xs : List (Nat × Nat)), xs ≠ [] →
      evalParams v (xs.map fun (p, off) => (p, off + 1)) = evalParams v xs + 1
  | [], h => absurd rfl h
  | [(p, off)], _ => by
    simp only [List.map, evalParams]
    grind
  | (p1, o1) :: (p2, o2) :: rest, _ => by
    have ih := evalParams_succ v ((p2, o2) :: rest) (by simp)
    simp only [List.map, evalParams] at ih ⊢
    rw [ih]
    grind

theorem eval_succ (v : Nat → Nat) (f : MaxForm) : f.succ.eval v = f.eval v + 1 := by
  unfold eval succ
  cases h : f.params with
  | nil => simp [evalParams]
  | cons hd tl =>
    have hne : f.params ≠ [] := by rw [h]; simp
    have hs := evalParams_succ v f.params hne
    rw [← h, hs]
    grind

theorem evalParams_mergeParams (v : Nat → Nat) :
    ∀ xs ys : List (Nat × Nat),
      evalParams v (mergeParams xs ys) = Nat.max (evalParams v xs) (evalParams v ys)
  | [], ys => by simp [mergeParams, evalParams]
  | x :: xs, [] => by simp [mergeParams, evalParams]
  | (p1, o1) :: xs, (p2, o2) :: ys => by
    unfold mergeParams
    split
    · have ih := evalParams_mergeParams v xs ((p2, o2) :: ys)
      simp only [evalParams] at ih ⊢
      rw [ih]; grind
    · split
      · have ih := evalParams_mergeParams v ((p1, o1) :: xs) ys
        simp only [evalParams] at ih ⊢
        rw [ih]; grind
      · have ih := evalParams_mergeParams v xs ys
        simp only [evalParams] at ih ⊢
        rw [ih]; grind

theorem eval_maxWith (v : Nat → Nat) (f g : MaxForm) :
    (f.maxWith g).eval v = Nat.max (f.eval v) (g.eval v) := by
  unfold eval maxWith
  rw [evalParams_mergeParams]
  grind

end MaxForm

/-- Insert a parameter ID into a sorted, deduplicated list. -/
def insertUnique (p : Nat) : List Nat → List Nat
  | [] => [p]
  | x :: xs =>
    if p < x then p :: x :: xs
    else if x < p then x :: insertUnique p xs
    else x :: xs

theorem mem_insertUnique {p q : Nat} :
    ∀ xs : List Nat, q ∈ insertUnique p xs ↔ q = p ∨ q ∈ xs
  | [] => by simp [insertUnique]
  | x :: xs => by
    unfold insertUnique
    split
    · simp [List.mem_cons]
    · split
      · simp only [List.mem_cons, mem_insertUnique xs]
        constructor
        · rintro (rfl | rfl | h) <;> simp [*]
        · rintro (rfl | rfl | h) <;> simp [*]
      · have hpx : p = x := by omega
        subst hpx
        simp only [List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · rintro (rfl | h)
          · exact Or.inl rfl
          · exact h

/-- Collect all `param` IDs appearing anywhere inside the RHS of an `imax`. -/
def collectImaxRhsParams (inRhs : Bool) : Level → List Nat → List Nat
  | .zero, acc => acc
  | .param p, acc => if inRhs then insertUnique p acc else acc
  | .succ a, acc => collectImaxRhsParams inRhs a acc
  | .max a b, acc =>
    let acc1 := collectImaxRhsParams inRhs a acc
    collectImaxRhsParams inRhs b acc1
  | .imax a b, acc =>
    let acc1 := collectImaxRhsParams inRhs a acc
    collectImaxRhsParams true b acc1

theorem mem_collectImaxRhsParams_mono (inRhs : Bool) (lv : Level) :
    ∀ acc q, q ∈ acc → q ∈ collectImaxRhsParams inRhs lv acc := by
  induction lv generalizing inRhs with
  | zero => intro acc q hq; exact hq
  | param p =>
    intro acc q hq
    unfold collectImaxRhsParams
    split
    · exact (mem_insertUnique acc).mpr (Or.inr hq)
    · exact hq
  | succ a ih =>
    intro acc q hq
    exact ih inRhs acc q hq
  | max a b iha ihb =>
    intro acc q hq
    exact ihb inRhs _ q (iha inRhs acc q hq)
  | imax a b iha ihb =>
    intro acc q hq
    exact ihb true _ q (iha inRhs acc q hq)

/-- Collect all `param` IDs in a level expression. -/
def allParams : Level → List Nat
  | .zero => []
  | .param p => [p]
  | .succ a => allParams a
  | .max a b => allParams a ++ allParams b
  | .imax a b => allParams a ++ allParams b

theorem collectImaxRhsParams_true_covers (lv : Level) :
    ∀ acc q, q ∈ allParams lv → q ∈ collectImaxRhsParams true lv acc := by
  induction lv with
  | zero => intro acc q hq; simp [allParams] at hq
  | param p =>
    intro acc q hq
    simp only [allParams, List.mem_singleton] at hq
    subst hq
    unfold collectImaxRhsParams
    simp only [↓reduceIte]
    exact (mem_insertUnique acc).mpr (Or.inl rfl)
  | succ a ih =>
    intro acc q hq
    exact ih acc q hq
  | max a b iha ihb =>
    intro acc q hq
    simp only [allParams, List.mem_append] at hq
    rcases hq with ha | hb
    · exact mem_collectImaxRhsParams_mono true b _ q (iha acc q ha)
    · exact ihb _ q hb
  | imax a b iha ihb =>
    intro acc q hq
    simp only [allParams, List.mem_append] at hq
    rcases hq with ha | hb
    · exact mem_collectImaxRhsParams_mono true b _ q (iha acc q ha)
    · exact ihb _ q hb

/-- Predicate that every `IMax` RHS parameter in `lv` is contained in `S`. -/
def ImaxRhsIn (S : List Nat) : Level → Prop
  | .zero => True
  | .param _ => True
  | .succ a => ImaxRhsIn S a
  | .max a b => ImaxRhsIn S a ∧ ImaxRhsIn S b
  | .imax a b => ImaxRhsIn S a ∧ (∀ q, q ∈ allParams b → q ∈ S)

theorem imaxRhsIn_of_allParams (S : List Nat) :
    ∀ lv : Level, (∀ q, q ∈ allParams lv → q ∈ S) → ImaxRhsIn S lv
  | .zero, _ => trivial
  | .param _, _ => trivial
  | .succ a, h => imaxRhsIn_of_allParams S a h
  | .max a b, h =>
    ⟨imaxRhsIn_of_allParams S a (fun q hq => h q (by simp [allParams, hq])),
     imaxRhsIn_of_allParams S b (fun q hq => h q (by simp [allParams, hq]))⟩
  | .imax a b, h =>
    ⟨imaxRhsIn_of_allParams S a (fun q hq => h q (by simp [allParams, hq])),
     fun q hq => h q (by simp [allParams, hq])⟩

theorem imaxRhsIn_of_collect_acc (lv : Level) :
    ∀ (acc S : List Nat),
      (∀ q, q ∈ collectImaxRhsParams false lv acc → q ∈ S) → ImaxRhsIn S lv := by
  induction lv with
  | zero => intro _ _ _; trivial
  | param _ => intro _ _ _; trivial
  | succ a ih =>
    intro acc S hsub
    exact ih acc S hsub
  | max a b iha ihb =>
    intro acc S hsub
    constructor
    · apply iha acc S
      intro q hq
      exact hsub q (mem_collectImaxRhsParams_mono false b _ q hq)
    · exact ihb _ S hsub
  | imax a b iha _ =>
    intro acc S hsub
    constructor
    · apply iha acc S
      intro q hq
      exact hsub q (mem_collectImaxRhsParams_mono true b _ q hq)
    · intro q hq
      exact hsub q (collectImaxRhsParams_true_covers b _ q hq)

/-- Evaluate `lv` to a `MaxForm` under a boolean assignment `mask : Nat → Bool`
    for parameters in `imaxParams`. -/
def evalBranch (imaxParams : List Nat) (mask : Nat → Bool) : Level → MaxForm
  | .zero => MaxForm.zero
  | .param p =>
    if p ∈ imaxParams then
      if mask p then ⟨1, [(p, 1)]⟩ else MaxForm.zero
    else
      ⟨0, [(p, 0)]⟩
  | .succ a => (evalBranch imaxParams mask a).succ
  | .max a b => (evalBranch imaxParams mask a).maxWith (evalBranch imaxParams mask b)
  | .imax a b =>
    let fb := evalBranch imaxParams mask b
    if fb.isIdenticallyZero then MaxForm.zero
    else (evalBranch imaxParams mask a).maxWith fb

/-- Shifted valuation matching `evalBranch`: if `p ∈ S` and `v p > 0`, `v' p = v p - 1`. -/
def shiftVal (S : List Nat) (v : Nat → Nat) (p : Nat) : Nat :=
  if p ∈ S && v p != 0 then v p - 1 else v p

def valMask (v : Nat → Nat) (p : Nat) : Bool :=
  v p != 0

theorem evalBranch_allParams_pos_or_zero (S : List Nat) (mask : Nat → Bool) :
    ∀ lv : Level, (∀ q, q ∈ allParams lv → q ∈ S) →
      (evalBranch S mask lv).isIdenticallyZero = true ∨
      1 ≤ (evalBranch S mask lv).constMin := by
  intro lv
  induction lv with
  | zero =>
    intro _; left; rfl
  | param p =>
    intro hmem
    have hp : p ∈ S := hmem p (by simp [allParams])
    unfold evalBranch
    simp only [hp, ↓reduceIte]
    cases mask p
    · left; rfl
    · right; exact Nat.le_refl 1
  | succ a _ =>
    intro _
    right
    unfold evalBranch MaxForm.succ
    dsimp only
    omega
  | max a b iha ihb =>
    intro hmem
    have ha := iha (fun q hq => hmem q (by simp [allParams, hq]))
    have hb := ihb (fun q hq => hmem q (by simp [allParams, hq]))
    unfold evalBranch
    rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
    · left
      unfold MaxForm.isIdenticallyZero at ha0 hb0 ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at ha0 hb0 ⊢
      unfold MaxForm.maxWith
      rw [ha0.1, ha0.2, hb0.1, hb0.2]
      simp [MaxForm.mergeParams]
    · right
      unfold MaxForm.maxWith
      grind
    · right
      unfold MaxForm.maxWith
      grind
    · right
      unfold MaxForm.maxWith
      grind
  | imax a b iha ihb =>
    intro hmem
    have _ha := iha (fun q hq => hmem q (by simp [allParams, hq]))
    have hb := ihb (fun q hq => hmem q (by simp [allParams, hq]))
    unfold evalBranch
    dsimp only
    split
    · left; rfl
    · rcases hb with hb0 | hb1
      · contradiction
      · right
        unfold MaxForm.maxWith
        grind

theorem evalBranch_sound (S : List Nat) (v : Nat → Nat) :
    ∀ lv : Level, ImaxRhsIn S lv →
      (evalBranch S (valMask v) lv).eval (shiftVal S v) = lv.eval v := by
  intro lv h_in
  induction lv with
  | zero => rfl
  | param p =>
    unfold evalBranch eval
    split
    · rename_i hp
      unfold valMask
      cases hvp : (v p != 0)
      · have hv0 : v p = 0 := by simp at hvp; exact hvp
        rw [hv0]; rfl
      · simp only [MaxForm.eval, MaxForm.evalParams, shiftVal, decide_eq_true hp, hvp,
          Bool.and_self, ↓reduceIte]
        have hvne : v p ≠ 0 := by simp at hvp; exact hvp
        simp only [Nat.max_def]
        split <;> (try split) <;> omega
    · rename_i hp
      simp only [MaxForm.eval, MaxForm.evalParams, shiftVal, decide_eq_false hp,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      simp only [Nat.max_def]
      split <;> (try split) <;> omega
  | succ a ih =>
    unfold evalBranch eval
    rw [MaxForm.eval_succ, ih h_in]
  | max a b iha ihb =>
    unfold evalBranch eval
    rw [MaxForm.eval_maxWith, iha h_in.1, ihb h_in.2]
  | imax a b iha ihb =>
    unfold evalBranch eval
    dsimp only
    have hb_in : ImaxRhsIn S b := imaxRhsIn_of_allParams S b h_in.2
    have hbeval : (evalBranch S (valMask v) b).eval (shiftVal S v) = b.eval v := ihb hb_in
    have h_pos_or_zero := evalBranch_allParams_pos_or_zero S (valMask v) b h_in.2
    split
    · rename_i hzero
      have h0 : (evalBranch S (valMask v) b).eval (shiftVal S v) = 0 :=
        MaxForm.eval_eq_zero_of_isIdenticallyZero hzero
      rw [hbeval] at h0
      simp [h0, MaxForm.eval_zero]
    · rename_i hnz
      rcases h_pos_or_zero with hzero | hpos
      · exact absurd hzero hnz
      · have hbge : 1 ≤ (evalBranch S (valMask v) b).eval (shiftVal S v) := by
          unfold MaxForm.eval
          grind
        rw [hbeval] at hbge
        have hbne : (b.eval v == 0) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        rw [hbne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [MaxForm.eval_maxWith, iha h_in.1, hbeval]

/-- Exhaustively check a boolean predicate over all `2^|ps|` assignments to `ps`. -/
def checkAllBranches : List Nat → ((Nat → Bool) → Bool) → Bool
  | [], f => f (fun _ => false)
  | p :: rest, f =>
    checkAllBranches rest (fun m => f (fun q => if q == p then false else m q)) &&
    checkAllBranches rest (fun m => f (fun q => if q == p then true else m q))

theorem evalBranch_eq_of_agree (S : List Nat) (m1 m2 : Nat → Bool)
    (hagree : ∀ p, p ∈ S → m1 p = m2 p) :
    ∀ lv : Level, evalBranch S m1 lv = evalBranch S m2 lv := by
  intro lv
  induction lv with
  | zero => rfl
  | param p =>
    unfold evalBranch
    split
    · rename_i hp
      rw [hagree p hp]
    · rfl
  | succ a ih => unfold evalBranch; rw [ih]
  | max a b iha ihb => unfold evalBranch; rw [iha, ihb]
  | imax a b iha ihb => unfold evalBranch; rw [iha, ihb]

theorem checkAllBranches_sound :
    ∀ (ps : List Nat) (f : (Nat → Bool) → Bool),
      checkAllBranches ps f = true →
      (∀ m1 m2 : Nat → Bool, (∀ p, p ∈ ps → m1 p = m2 p) → f m1 = f m2) →
      ∀ m : Nat → Bool, f m = true
  | [], f, hf, hdep, m => by
    unfold checkAllBranches at hf
    rw [hdep m (fun _ => false) (fun _ hp => by simp at hp)]
    exact hf
  | p :: rest, f, hf, hdep, m => by
    unfold checkAllBranches at hf
    simp only [Bool.and_eq_true] at hf
    have hdep_false : ∀ m1 m2 : Nat → Bool, (∀ q, q ∈ rest → m1 q = m2 q) →
        f (fun q => if q == p then false else m1 q) =
        f (fun q => if q == p then false else m2 q) := by
      intro m1 m2 hq
      apply hdep
      intro q hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hr
      · simp
      · split <;> simp [hq q hr]
    have hdep_true : ∀ m1 m2 : Nat → Bool, (∀ q, q ∈ rest → m1 q = m2 q) →
        f (fun q => if q == p then true else m1 q) =
        f (fun q => if q == p then true else m2 q) := by
      intro m1 m2 hq
      apply hdep
      intro q hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hr
      · simp
      · split <;> simp [hq q hr]
    cases hmp : m p
    · have h1 := checkAllBranches_sound rest _ hf.1 hdep_false m
      rw [← h1]
      apply hdep
      intro q _
      split
      · rename_i hqp; simp only [beq_iff_eq] at hqp; subst hqp; exact hmp
      · rfl
    · have h2 := checkAllBranches_sound rest _ hf.2 hdep_true m
      rw [← h2]
      apply hdep
      intro q _
      split
      · rename_i hqp; simp only [beq_iff_eq] at hqp; subst hqp; exact hmp
      · rfl

/-- Exact SBIR v1 universe-level equivalence checker matching `level_eq` in `level.rs`. -/
def levelEq (a b : Level) : Bool :=
  if a = b then true
  else
    let imaxParams := collectImaxRhsParams false b (collectImaxRhsParams false a [])
    checkAllBranches imaxParams fun mask =>
      decide (evalBranch imaxParams mask a = evalBranch imaxParams mask b)

/-- Main soundness theorem: if `levelEq a b = true`, then `a` and `b` evaluate
    to the exact same `Nat` under EVERY universe parameter valuation `v`. -/
theorem levelEq_sound {a b : Level} (h : levelEq a b = true) :
    ∀ v : Nat → Nat, a.eval v = b.eval v := by
  intro v
  unfold levelEq at h
  split at h
  · rename_i hab
    rw [hab]
  · dsimp only at h
    let imaxParams := collectImaxRhsParams false b (collectImaxRhsParams false a [])
    have hdep : ∀ m1 m2 : Nat → Bool, (∀ p, p ∈ imaxParams → m1 p = m2 p) →
        decide (evalBranch imaxParams m1 a = evalBranch imaxParams m1 b) =
        decide (evalBranch imaxParams m2 a = evalBranch imaxParams m2 b) := by
      intro m1 m2 hagree
      rw [evalBranch_eq_of_agree imaxParams m1 m2 hagree a,
          evalBranch_eq_of_agree imaxParams m1 m2 hagree b]
    have hbr := checkAllBranches_sound imaxParams _ h hdep (valMask v)
    simp only [decide_eq_true_eq] at hbr
    have ha_in : ImaxRhsIn imaxParams a := by
      apply imaxRhsIn_of_collect_acc a [] imaxParams
      intro q hq
      exact mem_collectImaxRhsParams_mono false b _ q hq
    have hb_in : ImaxRhsIn imaxParams b := by
      apply imaxRhsIn_of_collect_acc b (collectImaxRhsParams false a []) imaxParams
      intro q hq
      exact hq
    have ha_eq := evalBranch_sound imaxParams v a ha_in
    have hb_eq := evalBranch_sound imaxParams v b hb_in
    rw [← ha_eq, ← hb_eq, hbr]

/-! ### Concrete `imax` & `implies_congr` Soundness Theorems -/

theorem imax_zero_right (u : Level) (v : Nat → Nat) :
    (Level.imax u .zero).eval v = 0 := by
  simp [eval]

theorem imax_one_left (u : Level) (v : Nat → Nat) :
    (Level.imax (.succ .zero) u).eval v = u.eval v := by
  simp only [eval]
  split
  · simp_all
  · grind

theorem imax_succ_succ (u w : Level) (v : Nat → Nat) :
    (Level.imax (.succ u) (.succ w)).eval v = (Level.max (.succ u) (.succ w)).eval v := by
  simp [eval]

theorem imax_imax_zero (u w : Level) (v : Nat → Nat) :
    (Level.imax u (.imax w .zero)).eval v = (Level.imax u .zero).eval v := by
  simp [eval]

theorem implies_congr {a a' b b' : Level}
    (ha : ∀ v, a.eval v = a'.eval v)
    (hb : ∀ v, b.eval v = b'.eval v) :
    ∀ v, (Level.imax a b).eval v = (Level.imax a' b').eval v := by
  intro v
  simp only [eval, ha v, hb v]

end Level
end SiliconIR.Verify
