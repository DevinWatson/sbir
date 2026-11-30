/-
  SiliconIR.Examples.BitVecCert
  Flagship Example 1: 256-bit carry-less multiplication (`clmulMod` over GF(2)[x] mod x^256)
  certified via `by silicon_cert` with ZERO `Lean.ofReduceBool` and ZERO `sorry`.
-/

import SiliconIR.Tactic.SiliconCert

namespace SiliconIR.Examples

def bvA : BitString := BitString.ofNat 256 0x57
def bvB : BitString := BitString.ofNat 256 0x83
def bvExpected : BitString := BitString.ofNat 256 0x2b79

def bitvecGoal : EvalVM.CertGoal :=
  .bvClmulEq bvA bvB bvExpected

/-- Non-vacuous empty dyadic environment witness. -/
theorem emptyEnvOk : EvalVM.VmEnvOk {} { dyadics := #[] } :=
  ⟨rfl, fun _ h1 _ => absurd h1 (Nat.not_lt_zero _)⟩

/-- Kernel-checked 256-bit carry-less product certificate (ZERO `ofReduceBool`!). -/
theorem bitvec256_clmul_certified :
    bitvecGoal.Holds { dyadics := #[] } := by
  silicon_cert emptyEnvOk

/-- Exact `SBIR_EXACT_VM_V1` program + env for offline CPU/GPU/reference verification. -/
def bitvec256VmEnv : EvalVM.VmEnv :=
  { bits := #[bvA, bvB, bvExpected] }

def bitvec256VmProg : List EvalVM.VmOp :=
  [ .loadBits 0
  , .loadBits 1
  , .bvClmul 0 1
  , .loadBits 2
  , .bvEq 2 3 ]

end SiliconIR.Examples
