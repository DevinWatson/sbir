/-
  SiliconIR.Examples.DyadicEnclosure
  Flagship Example 2: Exact dyadic ball inequalities & Sylvester 2×2 positive-definiteness
  certified via `by silicon_cert` and `DyadicBall.sylvester_2x2_int` with ZERO floats in
  proof terms, ZERO `Lean.ofReduceBool`, and ZERO `sorry`.
-/

import SiliconIR.Tactic.SiliconCert

namespace SiliconIR.Examples

/-- Exact dyadic ball enclosure of 3/2 ± 2^-20 and 5/4 ± 2^-20. -/
def ballA : DyadicBall := ⟨3, -1, 1, -20⟩  -- [1.5 - 2^-20, 1.5 + 2^-20]
def ballB : DyadicBall := ⟨5, -2, 1, -20⟩  -- [1.25 - 2^-20, 1.25 + 2^-20]
def ballC : DyadicBall := ⟨11, -2, 0, 0⟩   -- exact 2.75

def dyadicEnv : EvalVM.VmEnv :=
  { dyadics := #[ballA, ballB, ballC] }

/-- Certified goal: for ANY exact rationals `x ∈ ballA`, `y ∈ ballB`, `z ∈ ballC`,
    both `0 < x - y` and `y < x` hold strictly. -/
def dyadicGoal : EvalVM.CertGoal :=
  .and (.dyPos (.sub (.const 0) (.const 1)))
       (.dyLt (.const 1) (.const 0))

/-- Kernel-checked dyadic inequality theorem parameterized over ANY valid `SemEnv`! -/
theorem dyadic_enclosure_certified (sem : EvalVM.SemEnv)
    (hok : EvalVM.VmEnvOk dyadicEnv sem) :
    dyadicGoal.Holds sem := by
  silicon_cert hok

/-- Concrete non-vacuity witness showing `dyadicEnv` is inhabited by exact rationals! -/
theorem dyadicEnv_inhabited :
    EvalVM.VmEnvOk dyadicEnv { dyadics := #[Q.ofDyadic 3 (-1), Q.ofDyadic 5 (-2), Q.ofDyadic 11 (-2)] } := by
  refine ⟨rfl, ?_⟩
  intro i h1 h2
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by simp [dyadicEnv] at h1; omega
  rcases hi with rfl | rfl | rfl
  · exact ballA.contains_center
  · exact ballB.contains_center
  · exact ballC.contains_center

/-- Concrete instantiated corollary: `0 < 3/2 - 5/4` and `5/4 < 3/2`, zero assumptions! -/
theorem dyadic_concrete_certified :
    dyadicGoal.Holds { dyadics := #[Q.ofDyadic 3 (-1), Q.ofDyadic 5 (-2), Q.ofDyadic 11 (-2)] } :=
  dyadic_enclosure_certified _ dyadicEnv_inhabited

/-- Sylvester 2×2 PD-shift theorem for matrix `[[4, 1], [1, 3]]`:
    strictly positive definite for ALL non-zero integer vectors `(u, v)`. -/
theorem matrix_4_1_1_3_pd (u v : Int) (hnz : u ≠ 0 ∨ v ≠ 0) :
    0 < 4 * u * u + 2 * 1 * u * v + 3 * v * v :=
  DyadicBall.sylvester_2x2_int (by omega) (by omega) hnz

/-- Real 2×2 DyadicBall Sylvester determinant positivity (`a00 > 0 ∧ a00 * a11 - a01^2 > 0`)
    for EVERY exact rational matrix `[[x00, x01], [x01, x11]]` inside the `± 2^-20` balls,
    certified directly via `by silicon_cert` (uses `DyadicBall.mul_sound` & `sqr_sound`,
    ZERO `Lean.ofReduceBool`!). -/
def pd2x2Env : EvalVM.VmEnv :=
  { dyadics := #[⟨4, 0, 1, -20⟩, ⟨1, 0, 1, -20⟩, ⟨3, 0, 1, -20⟩] }

def pd2x2Goal : EvalVM.CertGoal :=
  .and (.dyPos (.const 0))
       (.dyPos (.sub (.mul (.const 0) (.const 2)) (.sqr (.const 1))))

theorem dyadic_pd2x2_ball_certified (sem : EvalVM.SemEnv)
    (hok : EvalVM.VmEnvOk pd2x2Env sem) :
    pd2x2Goal.Holds sem := by
  silicon_cert hok

/-- Real `sqrt(2)` DyadicBall squaring enclosure (`2 - 2^-28 < x^2 < 2 + 2^-28`) for EVERY
    exact rational `x ∈ [(2*6074001000+1)*2^-33 ± 2^-33]`, certified directly in Lean via
    `by silicon_cert` (`DyadicBall.sqr_sound`, ZERO `Lean.ofReduceBool`!). -/
def sqrt2Env : EvalVM.VmEnv :=
  { dyadics := #[
      ⟨2 * 6074001000 + 1, -33, 1, -33⟩,
      ⟨2 * (1 <<< 28) - 1, -28, 0, 0⟩,
      ⟨2 * (1 <<< 28) + 1, -28, 0, 0⟩
    ] }

def sqrt2Goal : EvalVM.CertGoal :=
  .and (.dyLt (.const 1) (.sqr (.const 0)))
       (.dyLt (.sqr (.const 0)) (.const 2))

theorem dyadic_sqrt2_ball_certified (sem : EvalVM.SemEnv)
    (hok : EvalVM.VmEnvOk sqrt2Env sem) :
    sqrt2Goal.Holds sem := by
  silicon_cert hok

end SiliconIR.Examples
