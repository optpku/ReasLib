/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Analysis.InnerProductSpace.PiL2
import ReasLib.Analysis.InnerProductSpace.RelativeError

/-!
# Quasi-Newton secant equations and curvature

For a displacement `s` and gradient difference `y`, the Hessian and inverse
Hessian secant equations are `B s = y` and `H y = s`. The module relates them
by inversion and gives their matrix-vector forms. It also shows how a relative
error bound implies positive curvature and how collinear scaling changes the
right-hand side of the inverse secant equation.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapters 5 and 6.
-/

public section

open scoped InnerProductSpace

section

variable {𝕜 : Type*} [Semiring 𝕜]
variable {E : Type*} [AddCommMonoid E] [Module 𝕜 E]

/-- The inverse-Hessian form of the quasi-Newton equation for an endomorphism `H` and
secant data `y s` is `H y = s`. -/
@[expose] def satisfiesQuasiNewtonEquation (H : E →ₗ[𝕜] E) (y s : E) : Prop :=
  H y = s

/-- The Hessian-approximation form of the quasi-Newton equation for an endomorphism `B`
and secant data `s y` is `B s = y`. -/
@[expose] def satisfiesQuasiNewtonEquationHessianForm
    (B : E →ₗ[𝕜] E) (s y : E) : Prop :=
  B s = y

/-- A left inverse `B` of `H` converts the inverse-Hessian quasi-Newton equation for `H`
to the Hessian-form equation for `B`. -/
theorem QuasiNewton.hessianSecant_of_mul_eq_one
    {H B : E →ₗ[𝕜] E} (hBH : B * H = 1) {y s : E}
    (hQN : satisfiesQuasiNewtonEquation H y s) :
    satisfiesQuasiNewtonEquationHessianForm B s y := by
  rw [satisfiesQuasiNewtonEquation] at hQN
  rw [satisfiesQuasiNewtonEquationHessianForm, ← hQN]
  simpa only [Module.End.mul_apply, Module.End.one_apply] using LinearMap.congr_fun hBH y

/-- A left inverse `H` of `B` converts the Hessian-form quasi-Newton equation for `B`
to the inverse-Hessian equation for `H`. -/
theorem satisfiesQuasiNewtonEquation_of_mul_eq_one
    {H B : E →ₗ[𝕜] E} (hHB : H * B = 1) {s y : E}
    (hQN : satisfiesQuasiNewtonEquationHessianForm B s y) :
    satisfiesQuasiNewtonEquation H y s := by
  rw [satisfiesQuasiNewtonEquationHessianForm] at hQN
  rw [satisfiesQuasiNewtonEquation, ← hQN]
  simpa only [Module.End.mul_apply, Module.End.one_apply] using LinearMap.congr_fun hHB s

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Secant data `s y` satisfy the curvature condition when the real inner product
`⟪s, y⟫_ℝ` is strictly positive. -/
@[expose] def satisfiesCurvatureCondition (s y : E) : Prop :=
  0 < ⟪s, y⟫_ℝ

/-- If `u ≠ 0` and `v` is within relative distance `β < 1` of `u`, then the
secant data `u, v` satisfy the curvature condition. -/
theorem QuasiNewton.curvature_of_norm_sub_le
    (u v : E) (β : ℝ) (hβ : β < 1)
    (hclose : ‖v - u‖ ≤ β * ‖u‖) (hu : u ≠ 0) :
    satisfiesCurvatureCondition u v := by
  rw [satisfiesCurvatureCondition]
  exact InnerProductSpace.real_inner_pos_of_norm_sub_le u v hu β hβ <| by
    simpa [norm_sub_rev] using hclose

/-- Under the Hessian-form quasi-Newton equation, the curvature pairing `⟪s, y⟫_ℝ` is the
quadratic form value `⟪s, B s⟫_ℝ`, so their positivity conditions are equivalent. -/
theorem QuasiNewton.curvature_iff_inner_apply_pos
    {B : E →ₗ[ℝ] E} {s y : E}
    (hQN : satisfiesQuasiNewtonEquationHessianForm B s y) :
    satisfiesCurvatureCondition s y ↔ 0 < ⟪s, B s⟫_ℝ := by
  rw [satisfiesQuasiNewtonEquationHessianForm] at hQN
  rw [satisfiesCurvatureCondition, ← hQN]

end

section

variable {n : ℕ}

/-- The inverse-Hessian secant equation for `H.toEuclideanLin` is equivalent to the
matrix-vector equation `H.mulVec y.ofLp = s.ofLp`. -/
theorem satisfiesQuasiNewtonEquation_toEuclideanLin_iff
    {H : Matrix (Fin n) (Fin n) ℝ} {y s : EuclideanSpace ℝ (Fin n)} :
    satisfiesQuasiNewtonEquation H.toEuclideanLin y s ↔ H.mulVec y.ofLp = s.ofLp := by
  rw [satisfiesQuasiNewtonEquation, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  exact (WithLp.ofLp_injective 2).eq_iff.symm

/-- The Hessian-form secant equation for `B.toEuclideanLin` is equivalent to the
matrix-vector equation `B.mulVec s.ofLp = y.ofLp`. -/
theorem satisfiesQuasiNewtonEquationHessianForm_toEuclideanLin_iff
    {B : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)} :
    satisfiesQuasiNewtonEquationHessianForm B.toEuclideanLin s y ↔ B.mulVec s.ofLp = y.ofLp := by
  rw [satisfiesQuasiNewtonEquationHessianForm, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  exact (WithLp.ofLp_injective 2).eq_iff.symm

/-- The curvature condition for real Euclidean vectors is strict positivity of their dot product. -/
theorem satisfiesCurvatureCondition_iff_dotProduct_pos
    {s y : EuclideanSpace ℝ (Fin n)} :
    satisfiesCurvatureCondition s y ↔ 0 < dotProduct s y := by
  rw [satisfiesCurvatureCondition, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]

/-- Under the Hessian-form secant equation for `B.toEuclideanLin`, strict curvature is
equivalent to positivity of the matrix quadratic form `dotProduct s (B.mulVec s)`. -/
theorem QuasiNewton.curvature_iff_dotProduct_mulVec_pos
    {B : Matrix (Fin n) (Fin n) ℝ} {s y : EuclideanSpace ℝ (Fin n)}
    (hQN : satisfiesQuasiNewtonEquationHessianForm B.toEuclideanLin s y) :
    satisfiesCurvatureCondition s y ↔ 0 < dotProduct s (B.mulVec s) := by
  rw [satisfiesCurvatureCondition_iff_dotProduct_pos]
  have hmul : B.mulVec s.ofLp = y.ofLp :=
    satisfiesQuasiNewtonEquationHessianForm_toEuclideanLin_iff.mp hQN
  change 0 < dotProduct s.ofLp y.ofLp ↔ 0 < dotProduct s.ofLp (B.mulVec s.ofLp)
  rw [hmul]

/-- Rearranging the collinear scaling identity `s = w / (1 + hᵀ w)` gives
`w = (1 + hᵀ w) • s` whenever the denominator is nonzero. -/
theorem QuasiNewton.eq_smul_of_collinearScaling
    (h s w : EuclideanSpace ℝ (Fin n)) (hdenom : 1 + dotProduct h.ofLp w.ofLp ≠ 0)
    (hs : s = (1 + dotProduct h.ofLp w.ofLp)⁻¹ • w) :
    w = (1 + dotProduct h.ofLp w.ofLp) • s := by
  rw [hs, smul_smul]
  simp [hdenom]

/-- If `w` is the image of `y` under `Hnext` and `s = w / (1 + hᵀ w)` with nonzero
denominator, the induced Euclidean operator satisfies the inverse-form secant equation
with right-hand side `(1 + hᵀ w) • s`. -/
theorem QuasiNewton.secant_of_collinearScaling
    (Hnext : Matrix (Fin n) (Fin n) ℝ) (h y s w : EuclideanSpace ℝ (Fin n))
    (hw : w.ofLp = Hnext.mulVec y.ofLp) (hdenom : 1 + dotProduct h.ofLp w.ofLp ≠ 0)
    (hs : s = (1 + dotProduct h.ofLp w.ofLp)⁻¹ • w) :
    satisfiesQuasiNewtonEquation Hnext.toEuclideanLin y ((1 + dotProduct h.ofLp w.ofLp) • s) := by
  refine satisfiesQuasiNewtonEquation_toEuclideanLin_iff.mpr ?_
  rw [← hw]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp)
    (QuasiNewton.eq_smul_of_collinearScaling h s w hdenom hs)

/-- If `w` is the matrix image of `y` under `Hnext` and `s = w / (1 + hᵀ w)` with nonzero
denominator, then `Hnext.mulVec y.ofLp` is the coordinate vector of `(1 + hᵀ w) • s`. -/
theorem QuasiNewton.mulVec_eq_smul_of_collinearScaling
    (Hnext : Matrix (Fin n) (Fin n) ℝ) (h y s w : EuclideanSpace ℝ (Fin n))
    (hw : w.ofLp = Hnext.mulVec y.ofLp) (hdenom : 1 + dotProduct h.ofLp w.ofLp ≠ 0)
    (hs : s = (1 + dotProduct h.ofLp w.ofLp)⁻¹ • w) :
    Hnext.mulVec y.ofLp = ((1 + dotProduct h.ofLp w.ofLp) • s).ofLp :=
  satisfiesQuasiNewtonEquation_toEuclideanLin_iff.mp
    (QuasiNewton.secant_of_collinearScaling Hnext h y s w hw hdenom hs)

end
