/-
  SiliconIR.Examples.HammerSlopDemo
  Realistic 400+ line Lean 4.37 benchmark of bloated "AI-slop" proofs alongside
  genuinely deep inductive theorems.
  Used to test `silicon-hammer-shrink` end-to-end:
    - Bloated 10-20 line manual `have`/`calc`/`rw`/`cases`/`with_unfolding_all`
      proofs should compress to kernel-verified 1-line tactics.
    - Deep inductive theorems should be preserved (`kept_original`).
  Init-only Lean 4.37; zero `sorry`, zero `ofReduceBool`, zero `native_decide`.
-/

namespace SiliconIR.Examples.HammerSlopDemo

/-! ## Section 1: Bloated `Nat` Arithmetic & `calc` Shuffling -/

theorem nat_comm_assoc_slop (a b c d : Nat) :
    (a + b) + (c + d) = (d + b) + (c + a) := by
  have h1 : (a + b) + (c + d) = a + (b + (c + d)) := by
    rw [Nat.add_assoc]
  have h2 : b + (c + d) = (b + c) + d := by
    rw [Nat.add_assoc]
  have h3 : (b + c) + d = d + (b + c) := by
    rw [Nat.add_comm]
  have h4 : a + (d + (b + c)) = (a + d) + (b + c) := by
    rw [Nat.add_assoc]
  have h5 : a + d = d + a := by
    rw [Nat.add_comm]
  calc (a + b) + (c + d)
      = a + (b + (c + d)) := h1
    _ = a + ((b + c) + d) := by rw [h2]
    _ = a + (d + (b + c)) := by rw [h3]
    _ = (a + d) + (b + c) := h4
    _ = (d + a) + (b + c) := by rw [h5]
    _ = (d + b) + (c + a) := by
      omega

theorem nat_ineq_chain_slop (x y z : Nat) (h1 : x + 3 ≤ y) (h2 : y * 2 ≤ z + 4) :
    2 * x + 2 ≤ z := by
  have h3 : 2 * (x + 3) ≤ 2 * y := by
    omega
  have h4 : 2 * y = y * 2 := by
    rw [Nat.mul_comm]
  have h5 : 2 * x + 6 = 2 * (x + 3) := by
    omega
  have h6 : 2 * x + 6 ≤ y * 2 := by
    rw [← h4]
    rw [← h5] at h3
    exact h3
  have h7 : 2 * x + 6 ≤ z + 4 := by
    exact Nat.le_trans h6 h2
  omega

theorem nat_square_linear_slop (a b : Nat) (ha : a ≤ 10) (hb : b ≤ 5) :
    3 * a + 4 * b ≤ 50 := by
  have h1 : 3 * a ≤ 3 * 10 := by
    omega
  have h2 : 4 * b ≤ 4 * 5 := by
    omega
  have h3 : 3 * 10 = 30 := by
    rfl
  have h4 : 4 * 5 = 20 := by
    rfl
  rw [h3] at h1
  rw [h4] at h2
  have h5 : 3 * a + 4 * b ≤ 30 + 20 := by
    exact Nat.add_le_add h1 h2
  exact h5

theorem nat_sub_add_cancel_slop (n m k : Nat) (h : m ≤ n) :
    (n - m) + (m + k) = n + k := by
  have h1 : (n - m) + (m + k) = ((n - m) + m) + k := by
    rw [Nat.add_assoc]
  have h2 : (n - m) + m = n := by
    exact Nat.sub_add_cancel h
  rw [h1]
  rw [h2]

theorem nat_mod_bound_slop (a b : Nat) (hb : b > 0) :
    a % b + 1 ≤ b := by
  have h1 : a % b < b := by
    exact Nat.mod_lt a hb
  have h2 : a % b + 1 ≤ b := by
    exact h1
  exact h2

/-! ## Section 2: Bloated `Int` Inequalities & Case Splits -/

theorem int_linear_system_slop (x y z : Int)
    (h1 : x + y ≥ 10) (h2 : y - z ≤ 3) (h3 : z ≤ 2) :
    x + 5 ≥ 10 := by
  have hy : y ≤ z + 3 := by
    omega
  have hz : z + 3 ≤ 5 := by
    omega
  have h4 : y ≤ 5 := by
    omega
  omega

theorem int_abs_like_case_slop (a b : Int) :
    (if a ≥ b then a - b else b - a) ≥ 0 := by
  by_cases h : a ≥ b
  · simp only [h, ↓reduceIte]
    have h1 : a - b ≥ 0 := by omega
    exact h1
  · simp only [h, ↓reduceIte]
    have h2 : b - a ≥ 0 := by omega
    exact h2

theorem int_triangle_slop (a b c : Int) (h1 : a ≤ b + 2) (h2 : b ≤ c - 5) :
    a + 3 ≤ c := by
  have h3 : a ≤ (c - 5) + 2 := by
    omega
  have h4 : (c - 5) + 2 = c - 3 := by
    omega
  rw [h4] at h3
  omega

theorem int_max_bounds_slop (x y : Int) (hx : x ≤ 7) (hy : y ≤ 7) :
    (if x ≤ y then y else x) ≤ 7 := by
  by_cases h : x ≤ y
  · simp only [h, ↓reduceIte]
    exact hy
  · simp only [h, ↓reduceIte]
    exact hx

/-! ## Section 3: Bloated `Bool`, `Option`, and `Prod` Simp Chains -/

theorem bool_demorgan_slop (a b c : Bool) :
    (!(a && (b || c))) = (!a || (!b && !c)) := by
  cases a
  · cases b
    · cases c
      · rfl
      · rfl
    · cases c
      · rfl
      · rfl
  · cases b
    · cases c
      · rfl
      · rfl
    · cases c
      · rfl
      · rfl

theorem bool_xor_self_slop (b : Bool) :
    (b != b) = false := by
  cases b
  · have h : (false != false) = false := by rfl
    exact h
  · have h : (true != true) = false := by rfl
    exact h

theorem option_map_comp_slop {α β γ : Type} (f : α → β) (g : β → γ) (x : Option α) :
    (x.map f).map g = x.map (g ∘ f) := by
  cases x with
  | none =>
    simp only [Option.map_none]
  | some v =>
    simp only [Option.map_some]
    rfl

theorem option_getd_some_slop {α : Type} (d v : α) :
    (some v).getD d = v := by
  have h : (some v).getD d = v := by
    simp only [Option.getD_some]
  exact h

theorem prod_swap_swap_slop {α β : Type} (p : α × β) :
    p.swap.swap = p := by
  cases p with
  | mk a b =>
    have h1 : (a, b).swap = (b, a) := by rfl
    have h2 : (b, a).swap = (a, b) := by rfl
    simp only [Prod.swap]

/-! ## Section 4: Bloated `List` Structural Chains -/

theorem list_append_nil_slop {α : Type} (xs ys : List α) :
    (xs ++ []) ++ (ys ++ []) = xs ++ ys := by
  have h1 : xs ++ [] = xs := by
    simp only [List.append_nil]
  have h2 : ys ++ [] = ys := by
    simp only [List.append_nil]
  rw [h1]
  rw [h2]

theorem list_length_map_append_slop {α β : Type} (f : α → β) (xs ys : List α) :
    ((xs ++ ys).map f).length = xs.length + ys.length := by
  have h1 : (xs ++ ys).map f = xs.map f ++ ys.map f := by
    simp only [List.map_append]
  have h2 : (xs.map f ++ ys.map f).length = (xs.map f).length + (ys.map f).length := by
    simp only [List.length_append]
  have h3 : (xs.map f).length = xs.length := by
    simp only [List.length_map]
  have h4 : (ys.map f).length = ys.length := by
    simp only [List.length_map]
  rw [h1, h2, h3, h4]

theorem list_cons_append_slop {α : Type} (x y : α) (xs ys : List α) :
    ([x] ++ xs) ++ ([y] ++ ys) = x :: (xs ++ y :: ys) := by
  have h1 : [x] ++ xs = x :: xs := by
    rfl
  have h2 : [y] ++ ys = y :: ys := by
    rfl
  rw [h1, h2]
  simp only [List.cons_append]

theorem list_map_id_slop {α : Type} (xs : List α) :
    xs.map (fun x => x) = xs := by
  have h : (fun x : α => x) = id := by rfl
  rw [h]
  simp only [List.map_id]

/-! ## Section 5: Bloated Propositional Logic, Congruence & Decidable Facts -/

theorem prop_contrapositive_slop (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) (hnr : ¬R) :
    ¬P := by
  intro hp
  have hq : Q := by
    exact h1 hp
  have hr : R := by
    exact h2 hq
  exact hnr hr

theorem prop_and_or_distrib_slop (P Q R : Prop) :
    (P ∧ (Q ∨ R)) ↔ ((P ∧ Q) ∨ (P ∧ R)) := by
  constructor
  · intro h
    cases h with
    | intro hp hqr =>
      cases hqr with
      | inl hq =>
        left
        exact ⟨hp, hq⟩
      | inr hr =>
        right
        exact ⟨hp, hr⟩
  · intro h
    cases h with
    | inl hpq =>
      exact ⟨hpq.1, Or.inl hpq.2⟩
    | inr hpr =>
      exact ⟨hpr.1, Or.inr hpr.2⟩

theorem cong_pair_slop (f : Nat → Nat → Nat) (a b c d : Nat)
    (h1 : a = b) (h2 : c = d) :
    f a c = f b d := by
  have h3 : f a c = f b c := by
    rw [h1]
  have h4 : f b c = f b d := by
    rw [h2]
  exact Eq.trans h3 h4

theorem decide_arith_fact_slop :
    (List.range 12).length = 12 ∧ (17 * 19 = 323) := by
  have h1 : (List.range 12).length = 12 := by
    simp only [List.length_range]
  have h2 : 17 * 19 = 323 := by
    rfl
  exact ⟨h1, h2⟩

/-! ## Section 6: Bloated `with_unfolding_all` Wrappers -/

private def tagAdd (x y : Nat) : Nat := x + y + 1

theorem unfolding_rfl_slop (x : Nat) :
    tagAdd x 0 = x + 1 := by
  with_unfolding_all
  have h1 : tagAdd x 0 = x + 0 + 1 := by rfl
  have h2 : x + 0 = x := by rfl
  rw [h1, h2]

theorem unfolding_omega_slop (x y : Nat) (h : x ≤ y) :
    tagAdd x 2 ≤ tagAdd y 3 := by
  with_unfolding_all
  have h1 : tagAdd x 2 = x + 2 + 1 := by rfl
  have h2 : tagAdd y 3 = y + 3 + 1 := by rfl
  rw [h1, h2]
  omega

theorem unfolding_simp_slop (xs : List Nat) :
    tagAdd xs.length 0 = (xs ++ [0]).length := by
  with_unfolding_all
  have h1 : tagAdd xs.length 0 = xs.length + 0 + 1 := by rfl
  have h2 : (xs ++ [0]).length = xs.length + 1 := by simp
  rw [h1, h2]

theorem nat_distrib_add_slop (a b c : Nat) :
    (a + b) * 2 + c = 2 * a + 2 * b + c := by
  have h1 : (a + b) * 2 = 2 * (a + b) := by
    rw [Nat.mul_comm]
  have h2 : 2 * (a + b) = 2 * a + 2 * b := by
    rw [Nat.mul_add]
  rw [h1]
  rw [h2]

theorem int_five_var_chain_slop (a b c d e : Int)
    (h1 : a ≤ b + 1) (h2 : b ≤ c + 2) (h3 : c ≤ d + 3) (h4 : d ≤ e + 4) :
    a ≤ e + 10 := by
  have hab : a ≤ c + 3 := by
    omega
  have hac : a ≤ d + 6 := by
    omega
  have had : a ≤ e + 10 := by
    omega
  exact had

theorem bool_mux_assoc_slop (s1 s2 a b : Bool) :
    (if s1 then (if s2 then a else b) else b) =
    (if (s1 && s2) then a else b) := by
  cases s1
  · cases s2
    · rfl
    · rfl
  · cases s2
    · rfl
    · rfl

theorem list_take_zero_append_slop {α : Type} (xs ys : List α) :
    (xs.take 0 ++ ys) = ys := by
  have h1 : xs.take 0 = [] := by
    simp only [List.take_zero]
  have h2 : ([] : List α) ++ ys = ys := by
    simp only [List.nil_append]
  rw [h1]
  exact h2

theorem nat_min_le_both_slop (a b c : Nat) (h : a ≤ b) (h2 : a ≤ c) :
    a ≤ Nat.min b c := by
  by_cases hbc : b ≤ c
  · have hm : Nat.min b c = b := by
      simp only [Nat.min_def, hbc, ↓reduceIte]
    rw [hm]
    exact h
  · have hm : Nat.min b c = c := by
      simp only [Nat.min_def, hbc, ↓reduceIte]
    rw [hm]
    exact h2

theorem int_add_sub_cancel_slop (x y z : Int) :
    ((x + y) - y) + ((z - x) + x) = x + z := by
  have h1 : (x + y) - y = x := by
    omega
  have h2 : (z - x) + x = z := by
    omega
  rw [h1, h2]

theorem option_bind_some_slop {α β : Type} (x : α) (f : α → Option β) :
    (some x).bind f = f x := by
  have h1 : (some x).bind f = f x := by
    simp only [Option.bind_some]
  exact h1

/-! ## Section 7: Genuinely Deep Inductive Proofs (MUST be preserved!) -/

def sumUpTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumUpTo n + (n + 1)

theorem sumUpTo_closed_form (n : Nat) :
    2 * sumUpTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumUpTo
    have h1 : 2 * (sumUpTo k + (k + 1)) = 2 * sumUpTo k + 2 * (k + 1) := by
      rw [Nat.mul_add]
    rw [h1, ih]
    have h2 : k * (k + 1) + 2 * (k + 1) = (k + 2) * (k + 1) := by
      rw [← Nat.add_mul]
    rw [h2, Nat.mul_comm]

inductive BinTree (α : Type) where
  | leaf : α → BinTree α
  | node : BinTree α → BinTree α → BinTree α

def BinTree.mirror {α : Type} : BinTree α → BinTree α
  | .leaf a => .leaf a
  | .node l r => .node r.mirror l.mirror

def BinTree.size {α : Type} : BinTree α → Nat
  | .leaf _ => 1
  | .node l r => l.size + r.size + 1

theorem binTree_mirror_mirror {α : Type} (t : BinTree α) :
    t.mirror.mirror = t := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr =>
    simp only [BinTree.mirror]
    rw [ihl, ihr]

theorem binTree_size_mirror {α : Type} (t : BinTree α) :
    t.mirror.size = t.size := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr =>
    simp only [BinTree.mirror, BinTree.size]
    rw [ihl, ihr]
    omega

end SiliconIR.Examples.HammerSlopDemo
