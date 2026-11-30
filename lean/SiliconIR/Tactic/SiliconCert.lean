/-
  SiliconIR.Tactic.SiliconCert
  Layer 1 (Untrusted Search) -> Layer 2 (Exact Binary Boundary) bridge:
  - Untrusted IEEE-754 `Float` heuristics propose candidate dyadic witnesses
    (and are immediately discarded — floats NEVER cross into proofs or `.sbir`).
  - `by silicon_cert` discharges `CertGoal.Holds` goals via the kernel-checked
    reflection theorem `CertGoal.check_sound` with ZERO `Lean.ofReduceBool`.
-/

import SiliconIR.EvalVM.Soundness
import SiliconIR.Lower.SbirEmit

namespace SiliconIR.Tactic

/-- Layer 1 UNTRUSTED float hint generator: uses IEEE-754 `Float.sqrt` to propose
    an integer midpoint `m` near `sqrt(n) * 2^precBits`, returning a candidate exact
    `DyadicBall` with radius `± 1 * 2^-precBits`.
    NOTE: This function is UNTRUSTED and never appears in any certified proof term! -/
def untrustedFloatSqrtHint (n : Nat) (precBits : Nat) : DyadicBall :=
  let scale : Float := Float.pow 2.0 (Float.ofNat precBits)
  let approx : Float := Float.sqrt (Float.ofNat n) * scale
  let m : Int := Int.ofNat (Float.floor approx).toUInt64.toNat
  -- Ball [m - 1, m + 1] * 2^-precBits (width 2 * 2^-precBits around float hint)
  ⟨m, -(precBits : Int), 1, -(precBits : Int)⟩

/-- Layer 2 Compiler-Boundary Tactic:
    Discharges a goal of the form `CertGoal.Holds sem g` given `hok : VmEnvOk env sem`
    purely via `CertGoal.check_sound` + kernel `decide` (ZERO `Lean.ofReduceBool`). -/
macro "silicon_cert" hok:term : tactic =>
  `(tactic| exact SiliconIR.EvalVM.CertGoal.check_sound $hok _ (by decide))

end SiliconIR.Tactic
