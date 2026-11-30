/-
  SiliconIR.Primitives.BitString
  Canonical fixed-width binary bit strings matching SBIR v1 (`BITSTRINGS`)
  and `sbir-core/src/bignat.rs`, including carry-less multiplication (`clmulMod`).
-/

namespace SiliconIR

/-- Canonical fixed-width bit string (`val < 2 ^ bitLen`). -/
structure BitString where
  bitLen : Nat
  val : Nat
  lt_pow : val < 2 ^ bitLen
  deriving DecidableEq, Repr

namespace BitString

theorem pow2_pos (n : Nat) : 0 < 2 ^ n := Nat.two_pow_pos n

/-- Construct a canonical `BitString` by masking to `bitLen` bits. -/
def ofNat (bitLen : Nat) (v : Nat) : BitString :=
  ⟨bitLen, v % 2 ^ bitLen, Nat.mod_lt v (pow2_pos bitLen)⟩

def zero (bitLen : Nat) : BitString :=
  ⟨bitLen, 0, pow2_pos bitLen⟩

def bitAnd (a b : BitString) : Option BitString :=
  if a.bitLen == b.bitLen then some (ofNat a.bitLen (a.val &&& b.val)) else none

def bitOr (a b : BitString) : Option BitString :=
  if a.bitLen == b.bitLen then some (ofNat a.bitLen (a.val ||| b.val)) else none

def bitXor (a b : BitString) : Option BitString :=
  if a.bitLen == b.bitLen then some (ofNat a.bitLen (a.val ^^^ b.val)) else none

def bitNot (a : BitString) : BitString :=
  ofNat a.bitLen ((2 ^ a.bitLen - 1) - a.val)

def shl (a : BitString) (s : Nat) : BitString :=
  if s >= a.bitLen then zero a.bitLen else ofNat a.bitLen (a.val <<< s)

def shr (a : BitString) (s : Nat) : BitString :=
  ofNat a.bitLen (a.val >>> s)

def addMod (a b : BitString) : Option BitString :=
  if a.bitLen == b.bitLen then some (ofNat a.bitLen (a.val + b.val)) else none

def mulMod (a b : BitString) : Option BitString :=
  if a.bitLen == b.bitLen then some (ofNat a.bitLen (a.val * b.val)) else none

/-- Carry-less polynomial multiplication over GF(2)[x] mod x^bitLen.
    Stops immediately when remaining bits of `a` are zero for fast kernel reduction. -/
def clmulLoop (bitLen : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, a, b, acc =>
    if a == 0 then acc
    else
      let acc' := if (a &&& 1) == 1 then acc ^^^ b else acc
      clmulLoop bitLen k (a >>> 1) ((b <<< 1) % 2 ^ bitLen) acc'

def clmulMod (a b : BitString) : Option BitString :=
  if a.bitLen == b.bitLen then
    some (ofNat a.bitLen (clmulLoop a.bitLen a.bitLen a.val b.val 0))
  else
    none

/-- Convert canonical `BitString` to little-endian `u32` words for `.sbir` `LIMBS`. -/
def toU32Words (a : BitString) : Array UInt32 := Id.run do
  let nWords := (a.bitLen + 31) / 32
  let mut out : Array UInt32 := Array.mkEmpty nWords
  let mut cur := a.val
  for _ in [:nWords] do
    out := out.push (UInt32.ofNat (cur % (1 <<< 32)))
    cur := cur >>> 32
  return out

theorem ofNat_val (n v : Nat) : (ofNat n v).val = v % 2 ^ n := rfl

theorem bitXor_self (a : BitString) :
    bitXor a a = some (zero a.bitLen) := by
  simp [bitXor, ofNat, zero, Nat.xor_self]

theorem clmulLoop_zero_right (bitLen : Nat) :
    ∀ k a acc, clmulLoop bitLen k a 0 acc = acc := by
  intro k
  induction k with
  | zero => intro a acc; rfl
  | succ k ih =>
    intro a acc
    unfold clmulLoop
    by_cases ha : (a == 0) = true
    · simp [ha]
    · simp [ha, Nat.xor_zero, Nat.zero_shiftLeft, Nat.zero_mod, ih]

theorem clmulMod_zero_right (a : BitString) :
    clmulMod a (zero a.bitLen) = some (zero a.bitLen) := by
  simp [clmulMod, zero, clmulLoop_zero_right, ofNat]

end BitString
end SiliconIR
