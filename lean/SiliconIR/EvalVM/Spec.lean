/-
  SiliconIR.EvalVM.Spec
  Exact operational semantics of `SBIR_EXACT_VM_V1` matching
  `checker/sbir-core/src/vm.rs` opcode-for-opcode, with deterministic step budgets
  and zero floating-point operations.
-/

import SiliconIR.Primitives.BitString
import SiliconIR.Primitives.DyadicBall

namespace SiliconIR.EvalVM

/-- VM runtime values (zero floats). -/
inductive VmVal where
  | int (v : Int)
  | bits (v : BitString)
  | dyadic (v : DyadicBall)
  | bool (v : Bool)
  deriving DecidableEq, Repr

/-- Exact opcode set matching `spec/RULE_TABLE_v1.md` Section 4. -/
inductive VmOp where
  | loadInt (idx : Nat)
  | loadBits (idx : Nat)
  | loadDyadic (idx : Nat)
  | intAdd (s0 s1 : Nat)
  | intSub (s0 s1 : Nat)
  | intMul (s0 s1 : Nat)
  | intEq (s0 s1 : Nat)
  | intLt (s0 s1 : Nat)
  | intLe (s0 s1 : Nat)
  | bvAnd (s0 s1 : Nat)
  | bvOr (s0 s1 : Nat)
  | bvXor (s0 s1 : Nat)
  | bvNot (s0 : Nat)
  | bvShl (s0 shift : Nat)
  | bvShr (s0 shift : Nat)
  | bvAdd (s0 s1 : Nat)
  | bvMul (s0 s1 : Nat)
  | bvClmul (s0 s1 : Nat)
  | bvEq (s0 s1 : Nat)
  | dyAdd (s0 s1 : Nat)
  | dySub (s0 s1 : Nat)
  | dyMul (s0 s1 : Nat)
  | dySqr (s0 : Nat)
  | dyNeg (s0 : Nat)
  | dyLt (s0 s1 : Nat)
  | dyLe (s0 s1 : Nat)
  | dyStrictPos (s0 : Nat)
  | dyContainsZero (s0 : Nat)
  | boolNot (s0 : Nat)
  | boolAnd (s0 s1 : Nat)
  | boolOr (s0 s1 : Nat)
  deriving DecidableEq, Repr

/-- Constant pools loaded by `LOAD_*` opcodes. -/
structure VmEnv where
  ints : Array Int := #[]
  bits : Array BitString := #[]
  dyadics : Array DyadicBall := #[]
  deriving Repr

/-- Deterministic single-step SSA instruction executor. -/
def stepOp (env : VmEnv) (regs : Array VmVal) (op : VmOp) : Option VmVal :=
  match op with
  | .loadInt i => env.ints[i]?.map VmVal.int
  | .loadBits i => env.bits[i]?.map VmVal.bits
  | .loadDyadic i => env.dyadics[i]?.map VmVal.dyadic
  | .intAdd s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.int a), some (.int b) => some (.int (a + b))
    | _, _ => none
  | .intSub s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.int a), some (.int b) => some (.int (a - b))
    | _, _ => none
  | .intMul s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.int a), some (.int b) => some (.int (a * b))
    | _, _ => none
  | .intEq s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.int a), some (.int b) => some (.bool (decide (a = b)))
    | _, _ => none
  | .intLt s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.int a), some (.int b) => some (.bool (decide (a < b)))
    | _, _ => none
  | .intLe s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.int a), some (.int b) => some (.bool (decide (a ≤ b)))
    | _, _ => none
  | .bvAnd s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.bits a), some (.bits b) => (a.bitAnd b).map VmVal.bits
    | _, _ => none
  | .bvOr s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.bits a), some (.bits b) => (a.bitOr b).map VmVal.bits
    | _, _ => none
  | .bvXor s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.bits a), some (.bits b) => (a.bitXor b).map VmVal.bits
    | _, _ => none
  | .bvNot s0 =>
    match regs[s0]? with
    | some (.bits a) => some (.bits a.bitNot)
    | _ => none
  | .bvShl s0 shift =>
    match regs[s0]? with
    | some (.bits a) => some (.bits (a.shl shift))
    | _ => none
  | .bvShr s0 shift =>
    match regs[s0]? with
    | some (.bits a) => some (.bits (a.shr shift))
    | _ => none
  | .bvAdd s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.bits a), some (.bits b) => (a.addMod b).map VmVal.bits
    | _, _ => none
  | .bvMul s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.bits a), some (.bits b) => (a.mulMod b).map VmVal.bits
    | _, _ => none
  | .bvClmul s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.bits a), some (.bits b) => (a.clmulMod b).map VmVal.bits
    | _, _ => none
  | .bvEq s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.bits a), some (.bits b) =>
      if a.bitLen == b.bitLen then some (.bool (decide (a = b))) else none
    | _, _ => none
  | .dyAdd s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.dyadic a), some (.dyadic b) => some (.dyadic (a.add b))
    | _, _ => none
  | .dySub s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.dyadic a), some (.dyadic b) => some (.dyadic (a.sub b))
    | _, _ => none
  | .dyMul s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.dyadic a), some (.dyadic b) => some (.dyadic (a.mul b))
    | _, _ => none
  | .dySqr s0 =>
    match regs[s0]? with
    | some (.dyadic a) => some (.dyadic a.sqr)
    | _ => none
  | .dyNeg s0 =>
    match regs[s0]? with
    | some (.dyadic a) => some (.dyadic a.neg)
    | _ => none
  | .dyLt s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.dyadic a), some (.dyadic b) => some (.bool (a.strictlyLt b))
    | _, _ => none
  | .dyLe s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.dyadic a), some (.dyadic b) => some (.bool (a.certifiedLe b))
    | _, _ => none
  | .dyStrictPos s0 =>
    match regs[s0]? with
    | some (.dyadic a) => some (.bool a.strictlyPos)
    | _ => none
  | .dyContainsZero s0 =>
    match regs[s0]? with
    | some (.dyadic a) => some (.bool a.containsZero)
    | _ => none
  | .boolNot s0 =>
    match regs[s0]? with
    | some (.bool b) => some (.bool (!b))
    | _ => none
  | .boolAnd s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.bool a), some (.bool b) => some (.bool (a && b))
    | _, _ => none
  | .boolOr s0 s1 =>
    match regs[s0]?, regs[s1]? with
    | some (.bool a), some (.bool b) => some (.bool (a || b))
    | _, _ => none

/-- Deterministic step-budgeted evaluator. Exhausting `fuel` returns `none` (INCONCLUSIVE). -/
def evalLoop (env : VmEnv) (prog : List VmOp) (fuel : Nat) (regs : Array VmVal) : Option (Array VmVal) :=
  match prog, fuel with
  | [], _ => some regs
  | _ :: _, 0 => none
  | op :: rest, fuel' + 1 =>
    match stepOp env regs op with
    | none => none
    | some v => evalLoop env rest fuel' (regs.push v)

def evalVM (env : VmEnv) (prog : List VmOp) (fuel : Nat) : Option VmVal :=
  match evalLoop env prog fuel #[] with
  | none => none
  | some regs => regs.back?

/-- Exact numeric opcode ID matching `spec/RULE_TABLE_v1.md` Section 4. -/
def VmOp.wireCode : VmOp → UInt16
  | .loadInt _ => 1
  | .loadBits _ => 3
  | .loadDyadic _ => 4
  | .intAdd _ _ => 10
  | .intSub _ _ => 11
  | .intMul _ _ => 12
  | .intEq _ _ => 17
  | .intLt _ _ => 18
  | .intLe _ _ => 19
  | .bvAnd _ _ => 20
  | .bvOr _ _ => 21
  | .bvXor _ _ => 22
  | .bvNot _ => 23
  | .bvShl _ _ => 24
  | .bvShr _ _ => 25
  | .bvAdd _ _ => 26
  | .bvMul _ _ => 27
  | .bvClmul _ _ => 28
  | .bvEq _ _ => 29
  | .dyAdd _ _ => 30
  | .dySub _ _ => 31
  | .dyMul _ _ => 32
  | .dySqr _ => 33
  | .dyNeg _ => 34
  | .dyLt _ _ => 35
  | .dyLe _ _ => 36
  | .dyStrictPos _ => 37
  | .dyContainsZero _ => 38
  | .boolNot _ => 40
  | .boolAnd _ _ => 41
  | .boolOr _ _ => 42

end SiliconIR.EvalVM
