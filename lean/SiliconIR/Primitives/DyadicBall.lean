/-
  SiliconIR.Primitives.DyadicBall
  Exact rational semantics `Q` and outwardly-rounded exact `DyadicBall` interval
  arithmetic matching SBIR v1 (`DYADICS`) and `sbir-core/src/dyadic.rs`.
  Zero floating-point operations; all soundness theorems proved in Init-only Lean 4.37.
-/

namespace SiliconIR

/-- Exact rational number `num / den` (`den > 0`), used strictly for specification/proofs. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace Q

def ofInt (z : Int) : Q := ⟨z, 1, by omega⟩

def le (x y : Q) : Prop := x.num * (y.den : Int) ≤ y.num * (x.den : Int)
def lt (x y : Q) : Prop := x.num * (y.den : Int) < y.num * (x.den : Int)
def eqv (x y : Q) : Prop := x.num * (y.den : Int) = y.num * (x.den : Int)

def neg (x : Q) : Q := ⟨-x.num, x.den, x.den_pos⟩

def add (x y : Q) : Q :=
  ⟨x.num * (y.den : Int) + y.num * (x.den : Int), x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def sub (x y : Q) : Q := x.add y.neg

def mul (x y : Q) : Q :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

/-- Exact value `m * 2^e` in `Q`. -/
def ofDyadic (m : Int) (e : Int) : Q :=
  match e with
  | Int.ofNat k => ⟨m * ((2 ^ k : Nat) : Int), 1, by omega⟩
  | Int.negSucc k => ⟨m, 2 ^ (k + 1), Nat.two_pow_pos (k + 1)⟩

theorem den_pos_int (x : Q) : (0 : Int) < (x.den : Int) := by
  have h := x.den_pos; omega

theorem eqv_symm {x y : Q} (h : eqv x y) : eqv y x := h.symm

theorem le_of_eqv {x y : Q} (h : eqv x y) : le x y := Int.le_of_eq h

theorem le_refl (x : Q) : le x x := Int.le_refl _

theorem le_trans {x y z : Q} (hxy : le x y) (hyz : le y z) : le x z := by
  unfold le at *
  have hx := den_pos_int x
  have hy := den_pos_int y
  have hz := den_pos_int z
  have h1 := Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt hz)
  have h2 := Int.mul_le_mul_of_nonneg_right hyz (Int.le_of_lt hx)
  have h12 : x.num * (z.den : Int) * (y.den : Int) ≤ z.num * (x.den : Int) * (y.den : Int) := by
    grind
  exact Int.le_of_mul_le_mul_right h12 hy

theorem eqv_trans {x y z : Q} (hxy : eqv x y) (hyz : eqv y z) : eqv x z := by
  have h1 := le_trans (le_of_eqv hxy) (le_of_eqv hyz)
  have h2 := le_trans (le_of_eqv (eqv_symm hyz)) (le_of_eqv (eqv_symm hxy))
  unfold le eqv at *; omega

theorem lt_of_le_of_lt {x y z : Q} (hxy : le x y) (hyz : lt y z) : lt x z := by
  unfold le lt at *
  have hx := den_pos_int x
  have hy := den_pos_int y
  have hz := den_pos_int z
  have h1 := Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt hz)
  have h2 := Int.mul_lt_mul_of_pos_right hyz hx
  have h12 : x.num * (z.den : Int) * (y.den : Int) < z.num * (x.den : Int) * (y.den : Int) := by
    grind
  exact Int.lt_of_mul_lt_mul_right h12 (Int.le_of_lt hy)

theorem lt_of_lt_of_le {x y z : Q} (hxy : lt x y) (hyz : le y z) : lt x z := by
  unfold le lt at *
  have hx := den_pos_int x
  have hy := den_pos_int y
  have hz := den_pos_int z
  have h1 := Int.mul_lt_mul_of_pos_right hxy hz
  have h2 := Int.mul_le_mul_of_nonneg_right hyz (Int.le_of_lt hx)
  have h12 : x.num * (z.den : Int) * (y.den : Int) < z.num * (x.den : Int) * (y.den : Int) := by
    grind
  exact Int.lt_of_mul_lt_mul_right h12 (Int.le_of_lt hy)

theorem le_of_eqv_left {a b c : Q} (hab : eqv a b) (hbc : le b c) : le a c :=
  le_trans (le_of_eqv hab) hbc

theorem le_of_eqv_right {a b c : Q} (hab : le a b) (hbc : eqv b c) : le a c :=
  le_trans hab (le_of_eqv hbc)

theorem lt_of_eqv_right {a b c : Q} (hab : lt a b) (hbc : eqv b c) : lt a c :=
  lt_of_lt_of_le hab (le_of_eqv hbc)

theorem add_le_add {a b c d : Q} (hab : le a b) (hcd : le c d) : le (add a c) (add b d) := by
  unfold le add at *
  have ha := den_pos_int a
  have hb := den_pos_int b
  have hc := den_pos_int c
  have hd := den_pos_int d
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (Int.mul_pos hc hd))
  have h2 := Int.mul_le_mul_of_nonneg_right hcd (Int.le_of_lt (Int.mul_pos ha hb))
  simp only [Int.natCast_mul]
  grind

theorem add_eqv {a b c d : Q} (hab : eqv a b) (hcd : eqv c d) : eqv (add a c) (add b d) := by
  have h1 := add_le_add (le_of_eqv hab) (le_of_eqv hcd)
  have h2 := add_le_add (le_of_eqv (eqv_symm hab)) (le_of_eqv (eqv_symm hcd))
  unfold le eqv at *; omega

theorem neg_le_neg {a b : Q} (hab : le a b) : le (neg b) (neg a) := by
  unfold le neg at *; grind

theorem neg_eqv {a b : Q} (hab : eqv a b) : eqv (neg a) (neg b) := by
  unfold eqv neg at *; grind

/-- `ofDyadic (m * 2^k) e` represents the exact same rational as `ofDyadic m (e + k)`. -/
theorem ofDyadic_shift (m : Int) (e : Int) (k : Nat) :
    eqv (ofDyadic (m * ((2 ^ k : Nat) : Int)) e) (ofDyadic m (e + (k : Int))) := by
  unfold eqv ofDyadic
  cases e with
  | ofNat n =>
    have heq : Int.ofNat n + (k : Int) = Int.ofNat (n + k) := rfl
    rw [heq]
    simp only [Nat.pow_add, Int.natCast_mul]
    grind
  | negSucc n =>
    by_cases h : k ≤ n
    · have heq : Int.negSucc n + (k : Int) = Int.negSucc (n - k) := by
        simp only [Int.negSucc_eq]; omega
      rw [heq]
      have hpow : 2 ^ (n + 1) = 2 ^ (n - k + 1) * 2 ^ k := by
        rw [← Nat.pow_add]; congr 1; omega
      simp only [hpow, Int.natCast_mul]
      grind
    · have heq : Int.negSucc n + (k : Int) = Int.ofNat (k - (n + 1)) := by
        simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
      rw [heq]
      have hpow : 2 ^ k = 2 ^ (k - (n + 1)) * 2 ^ (n + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      simp only [hpow, Int.natCast_mul]
      grind

theorem ofDyadic_add_same (a b e : Int) :
    eqv (add (ofDyadic a e) (ofDyadic b e)) (ofDyadic (a + b) e) := by
  unfold eqv add ofDyadic
  cases e with
  | ofNat n => simp only [Nat.mul_one]; grind
  | negSucc n => simp only [Int.natCast_mul]; grind

theorem ofDyadic_neg (a e : Int) :
    eqv (ofDyadic (-a) e) (neg (ofDyadic a e)) := by
  unfold eqv ofDyadic neg
  cases e with
  | ofNat n => grind
  | negSucc n => grind

theorem ofDyadic_mul (a e1 b e2 : Int) :
    eqv (mul (ofDyadic a e1) (ofDyadic b e2)) (ofDyadic (a * b) (e1 + e2)) := by
  unfold eqv mul ofDyadic
  cases e1 with
  | ofNat n1 =>
    cases e2 with
    | ofNat n2 =>
      have heq : Int.ofNat n1 + Int.ofNat n2 = Int.ofNat (n1 + n2) := rfl
      rw [heq]; simp only [Nat.pow_add, Int.natCast_mul, Nat.mul_one]; grind
    | negSucc n2 =>
      by_cases h : n1 ≤ n2
      · have heq : Int.ofNat n1 + Int.negSucc n2 = Int.negSucc (n2 - n1) := by
          simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
        rw [heq]
        have hpow : 2 ^ (n2 + 1) = 2 ^ (n2 - n1 + 1) * 2 ^ n1 := by
          rw [← Nat.pow_add]; congr 1; omega
        simp only [hpow, Nat.one_mul, Int.natCast_mul]; grind
      · have heq : Int.ofNat n1 + Int.negSucc n2 = Int.ofNat (n1 - (n2 + 1)) := by
          simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
        rw [heq]
        have hpow : 2 ^ n1 = 2 ^ (n1 - (n2 + 1)) * 2 ^ (n2 + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        simp only [hpow, Nat.one_mul, Int.natCast_mul]; grind
  | negSucc n1 =>
    cases e2 with
    | ofNat n2 =>
      by_cases h : n2 ≤ n1
      · have heq : Int.negSucc n1 + Int.ofNat n2 = Int.negSucc (n1 - n2) := by
          simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
        rw [heq]
        have hpow : 2 ^ (n1 + 1) = 2 ^ (n1 - n2 + 1) * 2 ^ n2 := by
          rw [← Nat.pow_add]; congr 1; omega
        simp only [hpow, Nat.mul_one, Int.natCast_mul]; grind
      · have heq : Int.negSucc n1 + Int.ofNat n2 = Int.ofNat (n2 - (n1 + 1)) := by
          simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
        rw [heq]
        have hpow : 2 ^ n2 = 2 ^ (n2 - (n1 + 1)) * 2 ^ (n1 + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        simp only [hpow, Nat.mul_one, Int.natCast_mul]; grind
    | negSucc n2 =>
      have heq : Int.negSucc n1 + Int.negSucc n2 = Int.negSucc (n1 + n2 + 1) := by
        simp only [Int.negSucc_eq]; omega
      rw [heq]
      have hpow : 2 ^ (n1 + 1) * 2 ^ (n2 + 1) = 2 ^ (n1 + n2 + 1 + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      simp only [hpow]

theorem ofDyadic_le_of_le {a b e : Int} (h : a ≤ b) : le (ofDyadic a e) (ofDyadic b e) := by
  unfold le ofDyadic
  cases e with
  | ofNat k =>
    have hp : (0 : Int) ≤ ((2 ^ k : Nat) : Int) := Int.natCast_nonneg _
    have hm := Int.mul_le_mul_of_nonneg_right h hp
    dsimp only; omega
  | negSucc k =>
    have hp : (0 : Int) ≤ ((2 ^ (k + 1) : Nat) : Int) := Int.natCast_nonneg _
    exact Int.mul_le_mul_of_nonneg_right h hp

theorem ofDyadic_lt_of_lt {a b e : Int} (h : a < b) : lt (ofDyadic a e) (ofDyadic b e) := by
  unfold lt ofDyadic
  cases e with
  | ofNat k =>
    have hp : (0 : Int) < ((2 ^ k : Nat) : Int) := by have := Nat.two_pow_pos k; omega
    have hm := Int.mul_lt_mul_of_pos_right h hp
    dsimp only; omega
  | negSucc k =>
    have hp : (0 : Int) < ((2 ^ (k + 1) : Nat) : Int) := by have := Nat.two_pow_pos (k + 1); omega
    exact Int.mul_lt_mul_of_pos_right h hp

theorem ofDyadic_pos_of_pos {a e : Int} (h : 0 < a) : lt (ofInt 0) (ofDyadic a e) := by
  have h0 : eqv (ofInt 0) (ofDyadic 0 e) := by
    unfold eqv ofInt ofDyadic
    cases e <;> simp
  exact lt_of_le_of_lt (le_of_eqv h0) (ofDyadic_lt_of_lt h)

end Q

/-- Exact dyadic ball `[m * 2^mExp - err * 2^errExp, m * 2^mExp + err * 2^errExp]`. -/
structure DyadicBall where
  m : Int
  mExp : Int
  err : Nat
  errExp : Int
  deriving DecidableEq, Repr

namespace DyadicBall

def shiftInt (z : Int) (k : Nat) : Int := z * ((2 ^ k : Nat) : Int)
def shiftNat (n : Nat) (k : Nat) : Nat := n * 2 ^ k

def endpoints (a : DyadicBall) : Int × Int × Int :=
  let base := min a.mExp a.errExp
  let ms := shiftInt a.m (a.mExp - base).toNat
  let es := (shiftNat a.err (a.errExp - base).toNat : Int)
  (ms - es, ms + es, base)

def lowerQ (a : DyadicBall) : Q :=
  let (lo, _, base) := a.endpoints
  Q.ofDyadic lo base

def upperQ (a : DyadicBall) : Q :=
  let (_, hi, base) := a.endpoints
  Q.ofDyadic hi base

/-- Exact mathematical containment: `x ∈ [lowerQ a, upperQ a]`. -/
def Contains (a : DyadicBall) (x : Q) : Prop :=
  Q.le a.lowerQ x ∧ Q.le x a.upperQ

def neg (a : DyadicBall) : DyadicBall :=
  ⟨-a.m, a.mExp, a.err, a.errExp⟩

def add (a b : DyadicBall) : DyadicBall :=
  let mExp := min a.mExp b.mExp
  let m := shiftInt a.m (a.mExp - mExp).toNat + shiftInt b.m (b.mExp - mExp).toNat
  let errExp := min a.errExp b.errExp
  let err := shiftNat a.err (a.errExp - errExp).toNat + shiftNat b.err (b.errExp - errExp).toNat
  ⟨m, mExp, err, errExp⟩

def sub (a b : DyadicBall) : DyadicBall := a.add b.neg

def mul (a b : DyadicBall) : DyadicBall :=
  let m := a.m * b.m
  let mExp := a.mExp + b.mExp
  let e1 := a.mExp + b.errExp
  let e2 := b.mExp + a.errExp
  let e3 := a.errExp + b.errExp
  let errExp := min (min e1 e2) e3
  let t1 := shiftNat (a.m.natAbs * b.err) (e1 - errExp).toNat
  let t2 := shiftNat (b.m.natAbs * a.err) (e2 - errExp).toNat
  let t3 := shiftNat (a.err * b.err) (e3 - errExp).toNat
  ⟨m, mExp, t1 + t2 + t3, errExp⟩

def sqr (a : DyadicBall) : DyadicBall := a.mul a

def strictlyLt (a b : DyadicBall) : Bool :=
  let base := min (min a.mExp a.errExp) (min b.mExp b.errExp)
  let aHi := shiftInt a.m (a.mExp - base).toNat + (shiftNat a.err (a.errExp - base).toNat : Int)
  let bLo := shiftInt b.m (b.mExp - base).toNat - (shiftNat b.err (b.errExp - base).toNat : Int)
  decide (aHi < bLo)

def certifiedLe (a b : DyadicBall) : Bool :=
  let base := min (min a.mExp a.errExp) (min b.mExp b.errExp)
  let aHi := shiftInt a.m (a.mExp - base).toNat + (shiftNat a.err (a.errExp - base).toNat : Int)
  let bLo := shiftInt b.m (b.mExp - base).toNat - (shiftNat b.err (b.errExp - base).toNat : Int)
  decide (aHi ≤ bLo)

def strictlyPos (a : DyadicBall) : Bool :=
  let (lo, _, _) := a.endpoints
  decide (0 < lo)

def containsZero (a : DyadicBall) : Bool :=
  let (lo, hi, _) := a.endpoints
  decide (lo ≤ 0 ∧ 0 ≤ hi)

private theorem toNat_add_base {e base : Int} (h : base ≤ e) :
    base + ((e - base).toNat : Int) = e := by omega

private theorem ofDyadic_shiftInt_eqv (z : Int) {e base : Int} (h : base ≤ e) :
    Q.eqv (Q.ofDyadic (shiftInt z (e - base).toNat) base) (Q.ofDyadic z e) := by
  unfold shiftInt
  have h1 := Q.ofDyadic_shift z base (e - base).toNat
  rwa [toNat_add_base h] at h1

private theorem ofDyadic_shiftNat_eqv (n : Nat) {e base : Int} (h : base ≤ e) :
    Q.eqv (Q.ofDyadic (shiftNat n (e - base).toNat : Int) base) (Q.ofDyadic (n : Int) e) := by
  have h0 := ofDyadic_shiftInt_eqv (n : Int) h
  unfold shiftInt shiftNat at *
  simpa [Int.natCast_mul] using h0

private theorem lowerQ_eqv_sub (a : DyadicBall) :
    Q.eqv a.lowerQ (Q.sub (Q.ofDyadic a.m a.mExp) (Q.ofDyadic (a.err : Int) a.errExp)) := by
  dsimp only [lowerQ, endpoints, Q.sub]
  let base := min a.mExp a.errExp
  have hsub : shiftInt a.m (a.mExp - base).toNat - (shiftNat a.err (a.errExp - base).toNat : Int)
      = shiftInt a.m (a.mExp - base).toNat + -(shiftNat a.err (a.errExp - base).toNat : Int) := by omega
  change Q.eqv (Q.ofDyadic (shiftInt a.m (a.mExp - base).toNat - (shiftNat a.err (a.errExp - base).toNat : Int)) base) _
  rw [hsub]
  have h1 := Q.eqv_symm (Q.ofDyadic_add_same (shiftInt a.m (a.mExp - base).toNat)
    (-(shiftNat a.err (a.errExp - base).toNat : Int)) base)
  have hsm := ofDyadic_shiftInt_eqv a.m (Int.min_le_left a.mExp a.errExp)
  have hse := Q.eqv_trans (Q.ofDyadic_neg (shiftNat a.err (a.errExp - base).toNat : Int) base)
    (Q.neg_eqv (ofDyadic_shiftNat_eqv a.err (Int.min_le_right a.mExp a.errExp)))
  exact Q.eqv_trans h1 (Q.add_eqv hsm hse)

private theorem upperQ_eqv_add (a : DyadicBall) :
    Q.eqv a.upperQ (Q.add (Q.ofDyadic a.m a.mExp) (Q.ofDyadic (a.err : Int) a.errExp)) := by
  dsimp only [upperQ, endpoints]
  let base := min a.mExp a.errExp
  change Q.eqv (Q.ofDyadic (shiftInt a.m (a.mExp - base).toNat + (shiftNat a.err (a.errExp - base).toNat : Int)) base) _
  have h1 := Q.eqv_symm (Q.ofDyadic_add_same (shiftInt a.m (a.mExp - base).toNat)
    (shiftNat a.err (a.errExp - base).toNat : Int) base)
  have hsm := ofDyadic_shiftInt_eqv a.m (Int.min_le_left a.mExp a.errExp)
  have hse := ofDyadic_shiftNat_eqv a.err (Int.min_le_right a.mExp a.errExp)
  exact Q.eqv_trans h1 (Q.add_eqv hsm hse)

/-- Every `DyadicBall` contains its exact dyadic center `m * 2^mExp`. -/
theorem contains_center (a : DyadicBall) : a.Contains (Q.ofDyadic a.m a.mExp) := by
  have herr_nonneg : Q.le (Q.ofInt 0) (Q.ofDyadic (a.err : Int) a.errExp) := by
    unfold Q.le Q.ofInt Q.ofDyadic
    cases a.errExp with
    | ofNat k =>
      have hp : (0 : Int) ≤ ((2 ^ k : Nat) : Int) := Int.natCast_nonneg _
      have he : (0 : Int) ≤ (a.err : Int) := by omega
      have hmul := Int.mul_nonneg he hp
      dsimp only; omega
    | negSucc k => dsimp only; omega
  have hlo : Q.le (Q.sub (Q.ofDyadic a.m a.mExp) (Q.ofDyadic (a.err : Int) a.errExp)) (Q.ofDyadic a.m a.mExp) := by
    unfold Q.le Q.sub Q.add Q.neg
    have h1 : (0 : Int) ≤ (Q.ofDyadic (a.err : Int) a.errExp).num := by
      unfold Q.le Q.ofInt at herr_nonneg; dsimp only at herr_nonneg; omega
    have hm_den := Q.den_pos_int (Q.ofDyadic a.m a.mExp)
    have hprod := Int.mul_nonneg h1 (Int.le_of_lt hm_den)
    have hprod2 := Int.mul_nonneg hprod (Int.le_of_lt hm_den)
    simp only [Int.natCast_mul]
    grind
  have hhi : Q.le (Q.ofDyadic a.m a.mExp) (Q.add (Q.ofDyadic a.m a.mExp) (Q.ofDyadic (a.err : Int) a.errExp)) := by
    unfold Q.le Q.add
    have h1 : (0 : Int) ≤ (Q.ofDyadic (a.err : Int) a.errExp).num := by
      unfold Q.le Q.ofInt at herr_nonneg; dsimp only at herr_nonneg; omega
    have hm_den := Q.den_pos_int (Q.ofDyadic a.m a.mExp)
    have hprod := Int.mul_nonneg h1 (Int.le_of_lt hm_den)
    have hprod2 := Int.mul_nonneg hprod (Int.le_of_lt hm_den)
    simp only [Int.natCast_mul]
    grind
  exact ⟨Q.le_of_eqv_left (lowerQ_eqv_sub a) hlo, Q.le_of_eqv_right hhi (Q.eqv_symm (upperQ_eqv_add a))⟩

/-- `strictlyPos = true` certifies `0 < x` for EVERY rational `x` inside the ball. -/
theorem strictlyPos_sound {a : DyadicBall} {x : Q}
    (hpos : a.strictlyPos = true) (hx : a.Contains x) : Q.lt (Q.ofInt 0) x := by
  have hlo : 0 < (a.endpoints).1 := by
    unfold strictlyPos at hpos
    exact of_decide_eq_true hpos
  have h0lt : Q.lt (Q.ofInt 0) a.lowerQ := by
    unfold lowerQ
    exact Q.ofDyadic_pos_of_pos hlo
  exact Q.lt_of_lt_of_le h0lt hx.1

/-- `strictlyLt a b = true` certifies `x < y` for EVERY `x ∈ a` and `y ∈ b`. -/
theorem strictlyLt_sound {a b : DyadicBall} {x y : Q}
    (hlt : a.strictlyLt b = true) (hx : a.Contains x) (hy : b.Contains y) : Q.lt x y := by
  dsimp only [strictlyLt] at hlt
  simp only [decide_eq_true_eq] at hlt
  let base := min (min a.mExp a.errExp) (min b.mExp b.errExp)
  let aHi := shiftInt a.m (a.mExp - base).toNat + (shiftNat a.err (a.errExp - base).toNat : Int)
  let bLo := shiftInt b.m (b.mExp - base).toNat - (shiftNat b.err (b.errExp - base).toNat : Int)
  have hlt' : aHi < bLo := hlt
  have hba : base ≤ min a.mExp a.errExp := Int.min_le_left _ _
  have hbb : base ≤ min b.mExp b.errExp := Int.min_le_right _ _
  have ha_eq : Q.eqv a.upperQ (Q.ofDyadic aHi base) := by
    have h1 := upperQ_eqv_add a
    have hsm := Q.eqv_symm (ofDyadic_shiftInt_eqv a.m (Int.le_trans hba (Int.min_le_left _ _)))
    have hse := Q.eqv_symm (ofDyadic_shiftNat_eqv a.err (Int.le_trans hba (Int.min_le_right _ _)))
    have h2 := Q.ofDyadic_add_same (shiftInt a.m (a.mExp - base).toNat)
      (shiftNat a.err (a.errExp - base).toNat : Int) base
    exact Q.eqv_trans (Q.eqv_trans h1 (Q.add_eqv hsm hse)) h2
  have hb_eq : Q.eqv (Q.ofDyadic bLo base) b.lowerQ := by
    have hsub : bLo = shiftInt b.m (b.mExp - base).toNat + -(shiftNat b.err (b.errExp - base).toNat : Int) := by
      dsimp only [bLo]; omega
    have h1 := Q.eqv_symm (Q.ofDyadic_add_same (shiftInt b.m (b.mExp - base).toNat)
      (-(shiftNat b.err (b.errExp - base).toNat : Int)) base)
    have hsm := ofDyadic_shiftInt_eqv b.m (Int.le_trans hbb (Int.min_le_left _ _))
    have hse := Q.eqv_trans (Q.ofDyadic_neg (shiftNat b.err (b.errExp - base).toNat : Int) base)
      (Q.neg_eqv (ofDyadic_shiftNat_eqv b.err (Int.le_trans hbb (Int.min_le_right _ _))))
    have hcomb := Q.eqv_trans (Q.eqv_trans h1 (Q.add_eqv hsm hse)) (Q.eqv_symm (lowerQ_eqv_sub b))
    rw [hsub]; exact hcomb
  have hmid : Q.lt (Q.ofDyadic aHi base) (Q.ofDyadic bLo base) := Q.ofDyadic_lt_of_lt hlt'
  have h1 : Q.lt x (Q.ofDyadic bLo base) :=
    Q.lt_of_le_of_lt (Q.le_of_eqv_right hx.2 ha_eq) hmid
  exact Q.lt_of_lt_of_le (Q.lt_of_eqv_right h1 hb_eq) hy.1

/-- `certifiedLe a b = true` certifies `x ≤ y` for EVERY `x ∈ a` and `y ∈ b`. -/
theorem certifiedLe_sound {a b : DyadicBall} {x y : Q}
    (hle : a.certifiedLe b = true) (hx : a.Contains x) (hy : b.Contains y) : Q.le x y := by
  dsimp only [certifiedLe] at hle
  simp only [decide_eq_true_eq] at hle
  let base := min (min a.mExp a.errExp) (min b.mExp b.errExp)
  let aHi := shiftInt a.m (a.mExp - base).toNat + (shiftNat a.err (a.errExp - base).toNat : Int)
  let bLo := shiftInt b.m (b.mExp - base).toNat - (shiftNat b.err (b.errExp - base).toNat : Int)
  have hle' : aHi ≤ bLo := hle
  have hba : base ≤ min a.mExp a.errExp := Int.min_le_left _ _
  have hbb : base ≤ min b.mExp b.errExp := Int.min_le_right _ _
  have ha_eq : Q.eqv a.upperQ (Q.ofDyadic aHi base) := by
    have h1 := upperQ_eqv_add a
    have hsm := Q.eqv_symm (ofDyadic_shiftInt_eqv a.m (Int.le_trans hba (Int.min_le_left _ _)))
    have hse := Q.eqv_symm (ofDyadic_shiftNat_eqv a.err (Int.le_trans hba (Int.min_le_right _ _)))
    have h2 := Q.ofDyadic_add_same (shiftInt a.m (a.mExp - base).toNat)
      (shiftNat a.err (a.errExp - base).toNat : Int) base
    exact Q.eqv_trans (Q.eqv_trans h1 (Q.add_eqv hsm hse)) h2
  have hb_eq : Q.eqv (Q.ofDyadic bLo base) b.lowerQ := by
    have hsub : bLo = shiftInt b.m (b.mExp - base).toNat + -(shiftNat b.err (b.errExp - base).toNat : Int) := by
      dsimp only [bLo]; omega
    have h1 := Q.eqv_symm (Q.ofDyadic_add_same (shiftInt b.m (b.mExp - base).toNat)
      (-(shiftNat b.err (b.errExp - base).toNat : Int)) base)
    have hsm := ofDyadic_shiftInt_eqv b.m (Int.le_trans hbb (Int.min_le_left _ _))
    have hse := Q.eqv_trans (Q.ofDyadic_neg (shiftNat b.err (b.errExp - base).toNat : Int) base)
      (Q.neg_eqv (ofDyadic_shiftNat_eqv b.err (Int.le_trans hbb (Int.min_le_right _ _))))
    have hcomb := Q.eqv_trans (Q.eqv_trans h1 (Q.add_eqv hsm hse)) (Q.eqv_symm (lowerQ_eqv_sub b))
    rw [hsub]; exact hcomb
  have hmid : Q.le (Q.ofDyadic aHi base) (Q.ofDyadic bLo base) := Q.ofDyadic_le_of_le hle'
  exact Q.le_trans (Q.le_trans (Q.le_of_eqv_right hx.2 ha_eq) hmid) (Q.le_of_eqv_left hb_eq hy.1)

/-- `neg_sound`: exact interval negation preserves containment. -/
theorem neg_sound {a : DyadicBall} {x : Q} (hx : a.Contains x) : a.neg.Contains x.neg := by
  have hneg_lo : Q.eqv a.neg.lowerQ (Q.neg a.upperQ) := by
    dsimp only [lowerQ, upperQ, neg, endpoints, shiftInt]
    have h1 : -a.m * ((2 ^ (a.mExp - min a.mExp a.errExp).toNat : Nat) : Int)
        - (shiftNat a.err (a.errExp - min a.mExp a.errExp).toNat : Int)
        = -(a.m * ((2 ^ (a.mExp - min a.mExp a.errExp).toNat : Nat) : Int)
        + (shiftNat a.err (a.errExp - min a.mExp a.errExp).toNat : Int)) := by grind
    rw [h1]
    exact Q.ofDyadic_neg _ _
  have hneg_hi : Q.eqv a.neg.upperQ (Q.neg a.lowerQ) := by
    dsimp only [lowerQ, upperQ, neg, endpoints, shiftInt]
    have h1 : -a.m * ((2 ^ (a.mExp - min a.mExp a.errExp).toNat : Nat) : Int)
        + (shiftNat a.err (a.errExp - min a.mExp a.errExp).toNat : Int)
        = -(a.m * ((2 ^ (a.mExp - min a.mExp a.errExp).toNat : Nat) : Int)
        - (shiftNat a.err (a.errExp - min a.mExp a.errExp).toNat : Int)) := by grind
    rw [h1]
    exact Q.ofDyadic_neg _ _
  constructor
  · exact Q.le_of_eqv_left hneg_lo (Q.neg_le_neg hx.2)
  · exact Q.le_of_eqv_right (Q.neg_le_neg hx.1) (Q.eqv_symm hneg_hi)

/-- `add_sound`: exact interval addition preserves containment. -/
theorem add_sound {a b : DyadicBall} {x y : Q}
    (hx : a.Contains x) (hy : b.Contains y) : (a.add b).Contains (x.add y) := by
  have hm_eq : Q.eqv (Q.ofDyadic (a.add b).m (a.add b).mExp)
      (Q.add (Q.ofDyadic a.m a.mExp) (Q.ofDyadic b.m b.mExp)) := by
    unfold add
    have h1 := Q.eqv_symm (Q.ofDyadic_add_same (shiftInt a.m (a.mExp - min a.mExp b.mExp).toNat)
      (shiftInt b.m (b.mExp - min a.mExp b.mExp).toNat) (min a.mExp b.mExp))
    have h2 := ofDyadic_shiftInt_eqv a.m (Int.min_le_left a.mExp b.mExp)
    have h3 := ofDyadic_shiftInt_eqv b.m (Int.min_le_right a.mExp b.mExp)
    exact Q.eqv_trans h1 (Q.add_eqv h2 h3)
  have he_eq : Q.eqv (Q.ofDyadic ((a.add b).err : Int) (a.add b).errExp)
      (Q.add (Q.ofDyadic (a.err : Int) a.errExp) (Q.ofDyadic (b.err : Int) b.errExp)) := by
    unfold add
    simp only [Int.natCast_add]
    have h1 := Q.eqv_symm (Q.ofDyadic_add_same (shiftNat a.err (a.errExp - min a.errExp b.errExp).toNat : Int)
      (shiftNat b.err (b.errExp - min a.errExp b.errExp).toNat : Int) (min a.errExp b.errExp))
    have h2 := ofDyadic_shiftNat_eqv a.err (Int.min_le_left a.errExp b.errExp)
    have h3 := ofDyadic_shiftNat_eqv b.err (Int.min_le_right a.errExp b.errExp)
    exact Q.eqv_trans h1 (Q.add_eqv h2 h3)
  constructor
  · have hxy := Q.add_le_add (Q.le_of_eqv_left (Q.eqv_symm (lowerQ_eqv_sub a)) hx.1)
                             (Q.le_of_eqv_left (Q.eqv_symm (lowerQ_eqv_sub b)) hy.1)
    have h1 := Q.le_of_eqv (Q.eqv_trans (lowerQ_eqv_sub (a.add b)) (Q.add_eqv hm_eq (Q.neg_eqv he_eq)))
    have hrearr : Q.le
        (Q.sub (Q.add (Q.ofDyadic a.m a.mExp) (Q.ofDyadic b.m b.mExp))
               (Q.add (Q.ofDyadic (a.err : Int) a.errExp) (Q.ofDyadic (b.err : Int) b.errExp)))
        (Q.add (Q.sub (Q.ofDyadic a.m a.mExp) (Q.ofDyadic (a.err : Int) a.errExp))
               (Q.sub (Q.ofDyadic b.m b.mExp) (Q.ofDyadic (b.err : Int) b.errExp))) := by
      unfold Q.le Q.sub Q.add Q.neg
      simp only [Int.natCast_mul]
      grind
    exact Q.le_trans (Q.le_trans h1 hrearr) hxy
  · have hxy := Q.add_le_add (Q.le_of_eqv_right hx.2 (upperQ_eqv_add a))
                             (Q.le_of_eqv_right hy.2 (upperQ_eqv_add b))
    have hrearr : Q.le
        (Q.add (Q.add (Q.ofDyadic a.m a.mExp) (Q.ofDyadic (a.err : Int) a.errExp))
               (Q.add (Q.ofDyadic b.m b.mExp) (Q.ofDyadic (b.err : Int) b.errExp)))
        (Q.add (Q.add (Q.ofDyadic a.m a.mExp) (Q.ofDyadic b.m b.mExp))
               (Q.add (Q.ofDyadic (a.err : Int) a.errExp) (Q.ofDyadic (b.err : Int) b.errExp))) := by
      unfold Q.le Q.add
      simp only [Int.natCast_mul]
      grind
    have h2 := Q.le_of_eqv (Q.eqv_symm (Q.eqv_trans (upperQ_eqv_add (a.add b)) (Q.add_eqv hm_eq he_eq)))
    exact Q.le_trans (Q.le_trans hxy hrearr) h2

theorem sub_sound {a b : DyadicBall} {x y : Q}
    (hx : a.Contains x) (hy : b.Contains y) : (a.sub b).Contains (x.sub y) :=
  add_sound hx (neg_sound hy)

private theorem int_mul_abs_bound {u v R : Int} (hv1 : -R ≤ v) (hv2 : v ≤ R) :
    -((u.natAbs : Int) * R) ≤ u * v ∧ u * v ≤ (u.natAbs : Int) * R := by
  by_cases hu : 0 ≤ u
  · have habs : (u.natAbs : Int) = u := by omega
    rw [habs]
    have h1 := Int.mul_le_mul_of_nonneg_left hv1 hu
    have h2 := Int.mul_le_mul_of_nonneg_left hv2 hu
    constructor <;> grind
  · have hneg : 0 ≤ -u := by omega
    have habs : (u.natAbs : Int) = -u := by omega
    rw [habs]
    have h1 := Int.mul_le_mul_of_nonneg_left hv1 hneg
    have h2 := Int.mul_le_mul_of_nonneg_left hv2 hneg
    constructor <;> grind

private theorem int_ball_mul_bounds {X MA RA Y MB RB : Int}
    (hXlo : MA - RA ≤ X) (hXhi : X ≤ MA + RA)
    (hYlo : MB - RB ≤ Y) (hYhi : Y ≤ MB + RB) :
    MA * MB - ((MA.natAbs : Int) * RB + (MB.natAbs : Int) * RA + RA * RB) ≤ X * Y ∧
    X * Y ≤ MA * MB + ((MA.natAbs : Int) * RB + (MB.natAbs : Int) * RA + RA * RB) := by
  let dX := X - MA
  let dY := Y - MB
  have hdX1 : -RA ≤ dX := by dsimp only [dX]; omega
  have hdX2 : dX ≤ RA := by dsimp only [dX]; omega
  have hdY1 : -RB ≤ dY := by dsimp only [dY]; omega
  have hdY2 : dY ≤ RB := by dsimp only [dY]; omega
  have h1 := int_mul_abs_bound (u := MA) hdY1 hdY2
  have h2 := int_mul_abs_bound (u := MB) hdX1 hdX2
  have h3 := int_mul_abs_bound (u := dX) hdY1 hdY2
  have hdXabs : (dX.natAbs : Int) ≤ RA := by dsimp only [dX]; omega
  have hRB0 : 0 ≤ RB := by omega
  have h3' := Int.mul_le_mul_of_nonneg_right hdXabs hRB0
  have hid : X * Y = MA * MB + MA * dY + MB * dX + dX * dY := by
    dsimp only [dX, dY]; grind
  rw [hid]
  constructor <;> omega

private theorem ofDyadic_natAbs_num (z e : Int) :
    ((Q.ofDyadic z e).num.natAbs : Int) = (Q.ofDyadic (z.natAbs : Int) e).num := by
  unfold Q.ofDyadic
  cases e with
  | ofNat k =>
    dsimp only
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  | negSucc k => dsimp only

/-- `mul_sound`: exact outwardly-rounded dyadic ball multiplication preserves containment! -/
theorem mul_sound {a b : DyadicBall} {x y : Q}
    (hx : a.Contains x) (hy : b.Contains y) : (a.mul b).Contains (x.mul y) := by
  let mA := Q.ofDyadic a.m a.mExp
  let rA := Q.ofDyadic (a.err : Int) a.errExp
  let mB := Q.ofDyadic b.m b.mExp
  let rB := Q.ofDyadic (b.err : Int) b.errExp
  let aAbs := Q.ofDyadic (a.m.natAbs : Int) a.mExp
  let bAbs := Q.ofDyadic (b.m.natAbs : Int) b.mExp

  -- Midpoint equivalence: ofDyadic (a.mul b).m (a.mul b).mExp == mA * mB
  have hm_eq : Q.eqv (Q.ofDyadic (a.mul b).m (a.mul b).mExp) (Q.mul mA mB) :=
    Q.eqv_symm (Q.ofDyadic_mul a.m a.mExp b.m b.mExp)

  -- Error equivalence: ofDyadic (a.mul b).err (a.mul b).errExp == aAbs*rB + bAbs*rA + rA*rB
  have he_eq : Q.eqv (Q.ofDyadic ((a.mul b).err : Int) (a.mul b).errExp)
      (Q.add (Q.add (Q.mul aAbs rB) (Q.mul bAbs rA)) (Q.mul rA rB)) := by
    unfold mul
    let e1 := a.mExp + b.errExp
    let e2 := b.mExp + a.errExp
    let e3 := a.errExp + b.errExp
    let ee := min (min e1 e2) e3
    have h12 : ee ≤ min e1 e2 := Int.min_le_left _ _
    have he1 : ee ≤ e1 := Int.le_trans h12 (Int.min_le_left _ _)
    have he2 : ee ≤ e2 := Int.le_trans h12 (Int.min_le_right _ _)
    have he3 : ee ≤ e3 := Int.min_le_right _ _
    simp only [Int.natCast_add]
    have hs1 := Q.eqv_symm (Q.ofDyadic_add_same
      ((shiftNat (a.m.natAbs * b.err) (e1 - ee).toNat : Int) + (shiftNat (b.m.natAbs * a.err) (e2 - ee).toNat : Int))
      (shiftNat (a.err * b.err) (e3 - ee).toNat : Int) ee)
    have hs2 := Q.eqv_symm (Q.ofDyadic_add_same
      (shiftNat (a.m.natAbs * b.err) (e1 - ee).toNat : Int)
      (shiftNat (b.m.natAbs * a.err) (e2 - ee).toNat : Int) ee)
    have ht1 : Q.eqv (Q.ofDyadic (shiftNat (a.m.natAbs * b.err) (e1 - ee).toNat : Int) ee) (Q.mul aAbs rB) := by
      have h := ofDyadic_shiftNat_eqv (a.m.natAbs * b.err) he1
      have hm := Q.eqv_symm (Q.ofDyadic_mul (a.m.natAbs : Int) a.mExp (b.err : Int) b.errExp)
      simp only [Int.natCast_mul] at h
      exact Q.eqv_trans h hm
    have ht2 : Q.eqv (Q.ofDyadic (shiftNat (b.m.natAbs * a.err) (e2 - ee).toNat : Int) ee) (Q.mul bAbs rA) := by
      have h := ofDyadic_shiftNat_eqv (b.m.natAbs * a.err) he2
      have hm := Q.eqv_symm (Q.ofDyadic_mul (b.m.natAbs : Int) b.mExp (a.err : Int) a.errExp)
      simp only [Int.natCast_mul] at h
      exact Q.eqv_trans h hm
    have ht3 : Q.eqv (Q.ofDyadic (shiftNat (a.err * b.err) (e3 - ee).toNat : Int) ee) (Q.mul rA rB) := by
      have h := ofDyadic_shiftNat_eqv (a.err * b.err) he3
      have hm := Q.eqv_symm (Q.ofDyadic_mul (a.err : Int) a.errExp (b.err : Int) b.errExp)
      simp only [Int.natCast_mul] at h
      exact Q.eqv_trans h hm
    exact Q.eqv_trans hs1 (Q.add_eqv (Q.eqv_trans hs2 (Q.add_eqv ht1 ht2)) ht3)

  -- Unpack `mA - rA <= x <= mA + rA` and `mB - rB <= y <= mB + rB` into cleared-denominator integers
  have hx1 : Q.le (Q.sub mA rA) x := Q.le_of_eqv_left (Q.eqv_symm (lowerQ_eqv_sub a)) hx.1
  have hx2 : Q.le x (Q.add mA rA) := Q.le_of_eqv_right hx.2 (upperQ_eqv_add a)
  have hy1 : Q.le (Q.sub mB rB) y := Q.le_of_eqv_left (Q.eqv_symm (lowerQ_eqv_sub b)) hy.1
  have hy2 : Q.le y (Q.add mB rB) := Q.le_of_eqv_right hy.2 (upperQ_eqv_add b)

  let X  : Int := x.num * (mA.den : Int) * (rA.den : Int)
  let MA : Int := mA.num * (x.den : Int) * (rA.den : Int)
  let RA : Int := rA.num * (x.den : Int) * (mA.den : Int)
  let Y  : Int := y.num * (mB.den : Int) * (rB.den : Int)
  let MB : Int := mB.num * (y.den : Int) * (rB.den : Int)
  let RB : Int := rB.num * (y.den : Int) * (mB.den : Int)

  have hXlo : MA - RA ≤ X := by
    unfold Q.le Q.sub Q.add Q.neg at hx1; simp only [Int.natCast_mul] at hx1; dsimp only [X, MA, RA]; grind
  have hXhi : X ≤ MA + RA := by
    unfold Q.le Q.add at hx2; simp only [Int.natCast_mul] at hx2; dsimp only [X, MA, RA]; grind
  have hYlo : MB - RB ≤ Y := by
    unfold Q.le Q.sub Q.add Q.neg at hy1; simp only [Int.natCast_mul] at hy1; dsimp only [Y, MB, RB]; grind
  have hYhi : Y ≤ MB + RB := by
    unfold Q.le Q.add at hy2; simp only [Int.natCast_mul] at hy2; dsimp only [Y, MB, RB]; grind

  have hbounds := int_ball_mul_bounds hXlo hXhi hYlo hYhi

  have hMA_abs : (MA.natAbs : Int) = aAbs.num * (x.den : Int) * (rA.den : Int) := by
    dsimp only [MA, aAbs, mA]
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
        Int.natCast_mul, Int.natCast_mul, ofDyadic_natAbs_num]
  have hMB_abs : (MB.natAbs : Int) = bAbs.num * (y.den : Int) * (rB.den : Int) := by
    dsimp only [MB, bAbs, mB]
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
        Int.natCast_mul, Int.natCast_mul, ofDyadic_natAbs_num]

  have haAbs_den : aAbs.den = mA.den := by
    dsimp only [aAbs, mA, Q.ofDyadic]; cases a.mExp <;> rfl
  have hbAbs_den : bAbs.den = mB.den := by
    dsimp only [bAbs, mB, Q.ofDyadic]; cases b.mExp <;> rfl

  let Rtot := Q.add (Q.add (Q.mul aAbs rB) (Q.mul bAbs rA)) (Q.mul rA rB)
  have hDpos : (0 : Int) < ((mA.den : Int) * (mB.den : Int)) * ((rA.den : Int) * (rB.den : Int)) :=
    Int.mul_pos (Int.mul_pos (Q.den_pos_int mA) (Q.den_pos_int mB))
                (Int.mul_pos (Q.den_pos_int rA) (Q.den_pos_int rB))

  constructor
  · have hlo1 := Q.le_of_eqv (Q.eqv_trans (lowerQ_eqv_sub (a.mul b)) (Q.add_eqv hm_eq (Q.neg_eqv he_eq)))
    have hlo2 : Q.le (Q.sub (Q.mul mA mB) Rtot) (x.mul y) := by
      unfold Q.le Q.sub Q.add Q.neg Q.mul
      dsimp only [Rtot, Q.add, Q.mul]
      simp only [Int.natCast_mul, haAbs_den, hbAbs_den]
      have hstep := Int.mul_le_mul_of_nonneg_right hbounds.1 (Int.le_of_lt hDpos)
      rw [hMA_abs, hMB_abs] at hstep
      dsimp only [X, MA, RA, Y, MB, RB] at hstep
      have hL : (mA.num * (x.den : Int) * (rA.den : Int) * (mB.num * (y.den : Int) * (rB.den : Int)) -
          (aAbs.num * (x.den : Int) * (rA.den : Int) * (rB.num * (y.den : Int) * (mB.den : Int)) +
           bAbs.num * (y.den : Int) * (rB.den : Int) * (rA.num * (x.den : Int) * (mA.den : Int)) +
           rA.num * (x.den : Int) * (mA.den : Int) * (rB.num * (y.den : Int) * (mB.den : Int)))) *
          ((mA.den : Int) * (mB.den : Int) * ((rA.den : Int) * (rB.den : Int)))
        = (mA.num * mB.num * ((mA.den : Int) * (rB.den : Int) * ((mB.den : Int) * (rA.den : Int)) * ((rA.den : Int) * (rB.den : Int))) +
          -((aAbs.num * rB.num * ((mB.den : Int) * (rA.den : Int)) + bAbs.num * rA.num * ((mA.den : Int) * (rB.den : Int))) * ((rA.den : Int) * (rB.den : Int)) +
            rA.num * rB.num * ((mA.den : Int) * (rB.den : Int) * ((mB.den : Int) * (rA.den : Int)))) * ((mA.den : Int) * (mB.den : Int))) * ((x.den : Int) * (y.den : Int)) := by grind
      have hR : x.num * (mA.den : Int) * (rA.den : Int) * (y.num * (mB.den : Int) * (rB.den : Int)) *
          ((mA.den : Int) * (mB.den : Int) * ((rA.den : Int) * (rB.den : Int)))
        = x.num * y.num * ((mA.den : Int) * (mB.den : Int) * ((mA.den : Int) * (rB.den : Int) * ((mB.den : Int) * (rA.den : Int)) * ((rA.den : Int) * (rB.den : Int)))) := by grind
      rw [hL, hR] at hstep
      exact hstep
    exact Q.le_trans hlo1 hlo2
  · have hhi2 := Q.le_of_eqv (Q.eqv_symm (Q.eqv_trans (upperQ_eqv_add (a.mul b)) (Q.add_eqv hm_eq he_eq)))
    have hhi1 : Q.le (x.mul y) (Q.add (Q.mul mA mB) Rtot) := by
      unfold Q.le Q.add Q.mul
      dsimp only [Rtot, Q.add, Q.mul]
      simp only [Int.natCast_mul, haAbs_den, hbAbs_den]
      have hstep := Int.mul_le_mul_of_nonneg_right hbounds.2 (Int.le_of_lt hDpos)
      rw [hMA_abs, hMB_abs] at hstep
      dsimp only [X, MA, RA, Y, MB, RB] at hstep
      have hL : x.num * (mA.den : Int) * (rA.den : Int) * (y.num * (mB.den : Int) * (rB.den : Int)) *
          ((mA.den : Int) * (mB.den : Int) * ((rA.den : Int) * (rB.den : Int)))
        = x.num * y.num * ((mA.den : Int) * (mB.den : Int) * ((mA.den : Int) * (rB.den : Int) * ((mB.den : Int) * (rA.den : Int)) * ((rA.den : Int) * (rB.den : Int)))) := by grind
      have hR : (mA.num * (x.den : Int) * (rA.den : Int) * (mB.num * (y.den : Int) * (rB.den : Int)) +
          (aAbs.num * (x.den : Int) * (rA.den : Int) * (rB.num * (y.den : Int) * (mB.den : Int)) +
           bAbs.num * (y.den : Int) * (rB.den : Int) * (rA.num * (x.den : Int) * (mA.den : Int)) +
           rA.num * (x.den : Int) * (mA.den : Int) * (rB.num * (y.den : Int) * (mB.den : Int)))) *
          ((mA.den : Int) * (mB.den : Int) * ((rA.den : Int) * (rB.den : Int)))
        = (mA.num * mB.num * ((mA.den : Int) * (rB.den : Int) * ((mB.den : Int) * (rA.den : Int)) * ((rA.den : Int) * (rB.den : Int))) +
          ((aAbs.num * rB.num * ((mB.den : Int) * (rA.den : Int)) + bAbs.num * rA.num * ((mA.den : Int) * (rB.den : Int))) * ((rA.den : Int) * (rB.den : Int)) +
            rA.num * rB.num * ((mA.den : Int) * (rB.den : Int) * ((mB.den : Int) * (rA.den : Int)))) * ((mA.den : Int) * (mB.den : Int))) * ((x.den : Int) * (y.den : Int)) := by grind
      rw [hL, hR] at hstep
      exact hstep
    exact Q.le_trans hhi1 hhi2

/-- `sqr_sound`: exact dyadic ball squaring preserves containment! -/
theorem sqr_sound {a : DyadicBall} {x : Q} (hx : a.Contains x) :
    a.sqr.Contains (x.mul x) :=
  mul_sound hx hx

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -z := by omega
    have := Int.mul_nonneg hn hn
    grind

private theorem int_sq_pos {z : Int} (hz : z ≠ 0) : 0 < z * z := by
  by_cases h : 0 < z
  · exact Int.mul_pos h h
  · have hn : 0 < -z := by omega
    have := Int.mul_pos hn hn
    grind

/-- Sylvester 2×2 Positive-Definiteness Certificate Theorem over exact `Int`:
    If `x00 > 0` and `x00 * x11 - x01^2 > 0`, then for every non-zero `(u, v)`,
    `x00 * u^2 + 2 * x01 * u * v + x11 * v^2 > 0`. -/
theorem sylvester_2x2_int {x00 x01 x11 u v : Int}
    (h00 : 0 < x00) (hdet : 0 < x00 * x11 - x01 * x01) (hnz : u ≠ 0 ∨ v ≠ 0) :
    0 < x00 * u * u + 2 * x01 * u * v + x11 * v * v := by
  have hid : x00 * (x00 * u * u + 2 * x01 * u * v + x11 * v * v)
      = (x00 * u + x01 * v) * (x00 * u + x01 * v) + (x00 * x11 - x01 * x01) * (v * v) := by
    grind
  have hprod_pos : 0 < x00 * (x00 * u * u + 2 * x01 * u * v + x11 * v * v) := by
    rw [hid]
    by_cases hv : v = 0
    · subst hv
      have hu : u ≠ 0 := by cases hnz with | inl h => exact h | inr h => exact absurd rfl h
      have hxu : x00 * u ≠ 0 := Int.mul_ne_zero (Int.ne_of_gt h00) hu
      have hsq := int_sq_pos hxu
      grind
    · have hsq1 := int_sq_nonneg (x00 * u + x01 * v)
      have hv2 := int_sq_pos hv
      have h2 := Int.mul_pos hdet hv2
      omega
  by_cases hpos : 0 < x00 * u * u + 2 * x01 * u * v + x11 * v * v
  · exact hpos
  · have hle : x00 * u * u + 2 * x01 * u * v + x11 * v * v ≤ 0 := by omega
    have hmp := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt h00)
    grind

end DyadicBall
end SiliconIR
