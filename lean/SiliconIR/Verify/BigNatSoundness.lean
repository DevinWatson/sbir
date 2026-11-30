/-
  SiliconIR.Verify.BigNatSoundness
  Mechanized soundness of canonical multi-limb `BigNat` arithmetic (base 2^32,
  little-endian limbs, no trailing zero limbs), witness-checked `verifyDivMod`,
  and carry-less multiplication `clmul` / `clmulBit`, matching `checker/sbir-core/src/bignat.rs`.
  Init-only Lean 4.37; zero `sorry`, zero `ofReduceBool`, zero `native_decide`.
-/

namespace SiliconIR.Verify

namespace BigNat

/-- Limb base `2^32`. -/
def BASE : Nat := 4294967296

theorem base_pos : 0 < BASE := by decide

/-- Exact little-endian valuation of a limb list in `Nat`. -/
def toNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + BASE * toNat xs

/-- Every limb is strictly less than `2^32`. -/
def BoundedLimbs : List Nat → Prop
  | [] => True
  | x :: xs => x < BASE ∧ BoundedLimbs xs

/-- No trailing zero limbs (canonical representation). -/
def NoTrailingZero : List Nat → Prop
  | [] => True
  | [x] => x ≠ 0
  | _ :: xs => NoTrailingZero xs

/-- Canonical `BigNat` invariant: bounded limbs and no trailing zero. -/
def Canonical (xs : List Nat) : Prop :=
  BoundedLimbs xs ∧ NoTrailingZero xs

/-- Strip trailing zero limbs. -/
def normalize : List Nat → List Nat
  | [] => []
  | x :: xs =>
    match normalize xs with
    | [] => if x == 0 then [] else [x]
    | ys => x :: ys

theorem toNat_normalize (xs : List Nat) : toNat (normalize xs) = toNat xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold normalize
    cases h : normalize xs with
    | nil =>
      rw [h] at ih
      simp only [toNat] at ih ⊢
      split
      · rename_i hx
        simp only [beq_iff_eq] at hx
        rw [hx, ← ih]
        simp [toNat]
      · simp only [toNat, Nat.mul_zero, Nat.add_zero]
        rw [← ih]
        rfl
    | cons y ys =>
      rw [h] at ih
      simp only [toNat] at ih ⊢
      rw [ih]

theorem noTrailingZero_normalize (xs : List Nat) : NoTrailingZero (normalize xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    unfold normalize
    cases h : normalize xs with
    | nil =>
      dsimp only
      split
      · trivial
      · rename_i hx
        simp only [NoTrailingZero, beq_iff_eq] at *
        exact hx
    | cons y ys =>
      rw [h] at ih
      exact ih

theorem boundedLimbs_normalize {xs : List Nat} (hb : BoundedLimbs xs) :
    BoundedLimbs (normalize xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    unfold normalize
    cases h : normalize xs with
    | nil =>
      dsimp only
      split
      · trivial
      · exact ⟨hb.1, trivial⟩
    | cons y ys =>
      have ih' := ih hb.2
      rw [h] at ih'
      exact ⟨hb.1, ih'⟩

theorem canonical_normalize {xs : List Nat} (hb : BoundedLimbs xs) :
    Canonical (normalize xs) :=
  ⟨boundedLimbs_normalize hb, noTrailingZero_normalize xs⟩

theorem toNat_eq_zero_iff {xs : List Nat} (hc : NoTrailingZero xs) :
    toNat xs = 0 ↔ xs = [] := by
  induction xs with
  | nil => simp [toNat]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [NoTrailingZero] at hc
      simp only [toNat, Nat.mul_zero, Nat.add_zero]
      constructor
      · intro hx; exact absurd hx hc
      · intro h; cases h
    | cons y ys =>
      simp only [NoTrailingZero] at hc
      have ih' := ih hc
      constructor
      · intro h
        simp only [toNat] at h
        have h1 : toNat (y :: ys) = 0 := by
          have hmul : BASE * (y + BASE * toNat ys) = 0 := by omega
          have hne0 : BASE ≠ 0 := by decide
          exact (Nat.mul_eq_zero.mp hmul).resolve_left hne0
        have hnil := ih'.mp h1
        cases hnil
      · intro h; cases h

theorem toNat_pos_of_nonempty {xs : List Nat} (hc : NoTrailingZero xs) (hne : xs ≠ []) :
    0 < toNat xs := by
  have hnz : toNat xs ≠ 0 := by
    intro h0
    exact hne ((toNat_eq_zero_iff hc).mp h0)
  omega

/-- Ripple-carry limb addition with carry `c`. -/
def addLimbsAux : List Nat → List Nat → Nat → List Nat
  | [], [], c => if c == 0 then [] else [c]
  | x :: xs, [], c =>
    let s := x + c
    (s % BASE) :: addLimbsAux xs [] (s / BASE)
  | [], y :: ys, c =>
    let s := y + c
    (s % BASE) :: addLimbsAux [] ys (s / BASE)
  | x :: xs, y :: ys, c =>
    let s := x + y + c
    (s % BASE) :: addLimbsAux xs ys (s / BASE)

def addLimbs (xs ys : List Nat) : List Nat :=
  normalize (addLimbsAux xs ys 0)

theorem toNat_addLimbsAux :
    ∀ (xs ys : List Nat) (c : Nat),
      toNat (addLimbsAux xs ys c) = toNat xs + toNat ys + c
  | [], [], c => by
    unfold addLimbsAux
    split
    · rename_i hc; simp only [beq_iff_eq] at hc; simp [toNat, hc]
    · simp [toNat]
  | x :: xs, [], c => by
    unfold addLimbsAux
    have ih := toNat_addLimbsAux xs [] ((x + c) / BASE)
    simp only [toNat, Nat.add_zero] at ih ⊢
    rw [ih, Nat.mul_add]
    have hdiv := Nat.div_add_mod (x + c) BASE
    have hmul : BASE * ((x + c) / BASE) = (x + c) / BASE * BASE := Nat.mul_comm _ _
    omega
  | [], y :: ys, c => by
    unfold addLimbsAux
    have ih := toNat_addLimbsAux [] ys ((y + c) / BASE)
    simp only [toNat, Nat.zero_add] at ih ⊢
    rw [ih, Nat.mul_add]
    have hdiv := Nat.div_add_mod (y + c) BASE
    have hmul : BASE * ((y + c) / BASE) = (y + c) / BASE * BASE := Nat.mul_comm _ _
    omega
  | x :: xs, y :: ys, c => by
    unfold addLimbsAux
    have ih := toNat_addLimbsAux xs ys ((x + y + c) / BASE)
    simp only [toNat] at ih ⊢
    rw [ih, Nat.mul_add, Nat.mul_add]
    have hdiv := Nat.div_add_mod (x + y + c) BASE
    have hmul : BASE * ((x + y + c) / BASE) = (x + y + c) / BASE * BASE := Nat.mul_comm _ _
    omega

theorem toNat_addLimbs (xs ys : List Nat) :
    toNat (addLimbs xs ys) = toNat xs + toNat ys := by
  unfold addLimbs
  rw [toNat_normalize, toNat_addLimbsAux]
  omega

/-- Scalar limb multiplication `k * ys + c`. -/
def mulScalar (k : Nat) : List Nat → Nat → List Nat
  | [], c => if c == 0 then [] else [c]
  | y :: ys, c =>
    let p := k * y + c
    (p % BASE) :: mulScalar k ys (p / BASE)

theorem toNat_mulScalar (k : Nat) :
    ∀ (ys : List Nat) (c : Nat),
      toNat (mulScalar k ys c) = k * toNat ys + c
  | [], c => by
    unfold mulScalar
    split
    · rename_i hc; simp only [beq_iff_eq] at hc; simp [toNat, hc]
    · simp [toNat]
  | y :: ys, c => by
    unfold mulScalar
    have ih := toNat_mulScalar k ys ((k * y + c) / BASE)
    simp only [toNat] at ih ⊢
    rw [ih, Nat.mul_add]
    have hdiv := Nat.div_add_mod (k * y + c) BASE
    have hmul1 : k * (y + BASE * toNat ys) = k * y + k * (BASE * toNat ys) := Nat.mul_add _ _ _
    have hmul2 : k * (BASE * toNat ys) = BASE * (k * toNat ys) := by
      rw [← Nat.mul_assoc, Nat.mul_comm k BASE, Nat.mul_assoc]
    have hmul3 : BASE * ((k * y + c) / BASE) = (k * y + c) / BASE * BASE := Nat.mul_comm _ _
    omega

/-- Schoolbook multi-limb multiplication. -/
def mulLimbsAux : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, ys =>
    addLimbsAux (mulScalar x ys 0) (0 :: mulLimbsAux xs ys) 0

def mulLimbs (xs ys : List Nat) : List Nat :=
  normalize (mulLimbsAux xs ys)

theorem toNat_mulLimbsAux :
    ∀ (xs ys : List Nat), toNat (mulLimbsAux xs ys) = toNat xs * toNat ys
  | [], _ => by simp [mulLimbsAux, toNat]
  | x :: xs, ys => by
    unfold mulLimbsAux
    rw [toNat_addLimbsAux, toNat_mulScalar]
    simp only [toNat]
    rw [toNat_mulLimbsAux xs ys]
    have h1 : (x + BASE * toNat xs) * toNat ys = x * toNat ys + BASE * toNat xs * toNat ys :=
      Nat.add_mul _ _ _
    have h2 : BASE * toNat xs * toNat ys = BASE * (toNat xs * toNat ys) := Nat.mul_assoc _ _ _
    omega

theorem toNat_mulLimbs (xs ys : List Nat) :
    toNat (mulLimbs xs ys) = toNat xs * toNat ys := by
  unfold mulLimbs
  rw [toNat_normalize, toNat_mulLimbsAux]

/-- Lexicographic comparison of equal-length little-endian limb lists. -/
def ltSameLen : List Nat → List Nat → Bool
  | [], [] => false
  | x :: xs, y :: ys =>
    if ltSameLen xs ys then true
    else if xs == ys then decide (x < y)
    else false
  | _, _ => false

/-- Strict less-than comparison on canonical `BigNat`s. -/
def ltLimbs (xs ys : List Nat) : Bool :=
  if xs.length < ys.length then true
  else if ys.length < xs.length then false
  else ltSameLen xs ys

theorem toNat_lt_base_pow {xs : List Nat} (hb : BoundedLimbs xs) :
    toNat xs < BASE ^ xs.length := by
  induction xs with
  | nil => simp [toNat]
  | cons x xs ih =>
    simp only [toNat, List.length_cons, Nat.pow_succ]
    have hx : x < BASE := hb.1
    have hxs : toNat xs < BASE ^ xs.length := ih hb.2
    have hmul : BASE * toNat xs + BASE ≤ BASE * BASE ^ xs.length := by
      have : toNat xs + 1 ≤ BASE ^ xs.length := hxs
      calc BASE * toNat xs + BASE = BASE * (toNat xs + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ BASE * BASE ^ xs.length := Nat.mul_le_mul_left BASE this
    have hcomm : BASE ^ xs.length * BASE = BASE * BASE ^ xs.length := Nat.mul_comm _ _
    omega

theorem base_pow_le_toNat {xs : List Nat} (hc : NoTrailingZero xs) (hne : xs ≠ []) :
    BASE ^ (xs.length - 1) ≤ toNat xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [NoTrailingZero] at hc
      simp only [List.length_singleton, Nat.sub_self, Nat.pow_zero, toNat, Nat.mul_zero, Nat.add_zero]
      omega
    | cons y ys =>
      simp only [NoTrailingZero] at hc
      have ih' := ih hc (by simp)
      simp only [List.length_cons, Nat.add_sub_cancel, toNat, Nat.pow_succ] at ih' ⊢
      have hmul : BASE * BASE ^ ys.length ≤ BASE * (y + BASE * toNat ys) :=
        Nat.mul_le_mul_left BASE ih'
      have hcomm : BASE ^ ys.length * BASE = BASE * BASE ^ ys.length := Nat.mul_comm _ _
      omega

theorem toNat_lt_of_length_lt {xs ys : List Nat}
    (hbx : BoundedLimbs xs) (hcy : NoTrailingZero ys) (hlen : xs.length < ys.length) :
    toNat xs < toNat ys := by
  have hne : ys ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen
  have h1 : toNat xs < BASE ^ xs.length := toNat_lt_base_pow hbx
  have h2 : BASE ^ (ys.length - 1) ≤ toNat ys := base_pow_le_toNat hcy hne
  have hpow : BASE ^ xs.length ≤ BASE ^ (ys.length - 1) := by
    apply Nat.pow_le_pow_right base_pos
    omega
  omega

theorem ltSameLen_sound :
    ∀ xs ys : List Nat, xs.length = ys.length → BoundedLimbs xs → BoundedLimbs ys →
      ltSameLen xs ys = true → toNat xs < toNat ys
  | [], [], _, _, _, h => by simp [ltSameLen] at h
  | x :: xs, y :: ys, hlen, hbx, hby, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    unfold ltSameLen at h
    split at h
    · rename_i hlt
      have ih := ltSameLen_sound xs ys hlen hbx.2 hby.2 hlt
      simp only [toNat]
      have hx : x < BASE := hbx.1
      have hmul : BASE * toNat xs + BASE ≤ BASE * toNat ys := by
        have : toNat xs + 1 ≤ toNat ys := ih
        calc BASE * toNat xs + BASE = BASE * (toNat xs + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ BASE * toNat ys := Nat.mul_le_mul_left BASE this
      omega
    · split at h
      · rename_i heq
        simp only [beq_iff_eq] at heq
        simp only [decide_eq_true_eq] at h
        rw [heq]
        simp only [toNat]
        omega
      · cases h
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen

theorem ltLimbs_sound {xs ys : List Nat} (hcx : Canonical xs) (hcy : Canonical ys)
    (h : ltLimbs xs ys = true) : toNat xs < toNat ys := by
  unfold ltLimbs at h
  split at h
  · rename_i hlt
    exact toNat_lt_of_length_lt hcx.1 hcy.2 hlt
  · split at h
    · cases h
    · rename_i h1 h2
      have hlen : xs.length = ys.length := by omega
      exact ltSameLen_sound xs ys hlen hcx.1 hcy.1 h

/-- Witness-checked Euclidean division: `b != 0 && r < b && normalize a == add (mul b q) r`. -/
def verifyDivMod (a b q r : List Nat) : Bool :=
  !b.isEmpty && ltLimbs r b && (normalize a == addLimbs (mulLimbs b q) r)

theorem verifyDivMod_sound {a b q r : List Nat}
    (hb : Canonical b) (hr : Canonical r)
    (h : verifyDivMod a b q r = true) :
    toNat b ≠ 0 ∧ toNat r < toNat b ∧ toNat a = toNat b * toNat q + toNat r := by
  unfold verifyDivMod at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨hbne, hlt⟩, heq⟩ := h
  have hbnz : toNat b ≠ 0 := by
    intro h0
    have hnil := (toNat_eq_zero_iff hb.2).mp h0
    rw [hnil] at hbne
    simp at hbne
  have hrlb : toNat r < toNat b := ltLimbs_sound hr hb hlt
  have haeq : toNat a = toNat b * toNat q + toNat r := by
    have h1 := congrArg toNat heq
    rw [toNat_normalize, toNat_addLimbs, toNat_mulLimbs] at h1
    exact h1
  exact ⟨hbnz, hrlb, haeq⟩

/-! ### Carry-less Multiplication (`clmulBit` / `clmul` over `GF(2)[x]`) -/

/-- Single-bit step of carry-less multiplication: if bit `0` of `b` is 1, XOR `a` into `acc`. -/
def clmulBit (a b acc : Nat) : Nat :=
  if b % 2 == 1 then acc ^^^ a else acc

/-- Carry-less polynomial multiplication over `GF(2)` (`CLMUL`). -/
def clmulAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, a, b, acc =>
    let acc' := clmulBit a b acc
    clmulAux k (a * 2) (b / 2) acc'

def clmul (a b : Nat) (bits : Nat := 64) : Nat :=
  clmulAux bits a b 0

theorem clmulBit_zero_left (b acc : Nat) : clmulBit 0 b acc = acc := by
  unfold clmulBit
  split <;> simp [Nat.xor_zero]

theorem clmulAux_zero_left (k b acc : Nat) : clmulAux k 0 b acc = acc := by
  induction k generalizing b acc with
  | zero => rfl
  | succ k ih =>
    unfold clmulAux
    rw [clmulBit_zero_left]
    simp only [Nat.zero_mul]
    exact ih (b / 2) acc

theorem clmul_zero_left (b bits : Nat) : clmul 0 b bits = 0 :=
  clmulAux_zero_left bits b 0

theorem clmulAux_zero_right (k a acc : Nat) : clmulAux k a 0 acc = acc := by
  induction k generalizing a acc with
  | zero => rfl
  | succ k ih =>
    unfold clmulAux clmulBit
    simp [ih]

theorem clmul_zero_right (a bits : Nat) : clmul a 0 bits = 0 :=
  clmulAux_zero_right bits a 0

end BigNat
end SiliconIR.Verify
