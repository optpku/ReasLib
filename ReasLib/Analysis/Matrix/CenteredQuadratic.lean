/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.QuadraticAffine
public import ReasLib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-!
# Centered positive-definite quadratic objectives

For a positive-definite matrix `G`, the centered quadratic
`x ↦ (1 / 2) * xᵀ G x` is strictly positive away from its minimizer
at zero. It equals half the squared ellipsoid norm induced by `G`.
It can also be written as half the quadratic form of `G⁻¹` evaluated
at the gradient `G x`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 3.
-/

public section

namespace Matrix.CenteredQuadratic

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ)

/-- The centered objective of a positive-definite matrix is strictly positive away from its minimizer at zero. -/
theorem objective_pos
    (hG : G.PosDef) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    0 < quadraticObjective G 0 0 x := by
  have hQuad :
      0 < dotProduct x (G.mulVec x) := by
    -- Positive definiteness makes the centered quadratic form strictly positive.
    simpa [Matrix.toLpLin_apply] using
      hG.dotProduct_mulVec_pos (x := x.ofLp) (by simpa using hx)
  -- The centered objective is one half of that positive quadratic form.
  have hHalf :
      0 < (1 / 2 : ℝ) * dotProduct x (G.mulVec x) := by
    nlinarith
  simpa [quadraticObjective_apply, Matrix.toLpLin_apply] using hHalf

/-- For a positive-definite matrix G and g = G x, the centered objective at x equals
one half of the inverse quadratic form gᵀ G⁻¹ g. -/
theorem objective_eq_half_inverse_gradient_form
    (hG : G.PosDef) (x : EuclideanSpace ℝ ι) :
    let g : EuclideanSpace ℝ ι := Matrix.toEuclideanLin G x
    quadraticObjective G 0 0 x = (1 / 2 : ℝ) * dotProduct g (G⁻¹.mulVec g) := by
  let g : EuclideanSpace ℝ ι := Matrix.toEuclideanLin G x
  have hx_inv : x = Matrix.toEuclideanLin G⁻¹ g := by
    -- Applying the inverse matrix to `g = G x` recovers the original point.
    apply WithLp.ofLp_injective 2
    have hDet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
    simp only [g, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul G hDet, Matrix.one_mulVec]
  calc
    quadraticObjective G 0 0 x
        = (1 / 2 : ℝ) * dotProduct x g := by
            simp [quadraticObjective_apply, g]
    _ = (1 / 2 : ℝ) * dotProduct (Matrix.toEuclideanLin G⁻¹ g) g := by
          exact congrArg (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * dotProduct y g) hx_inv
    _ = (1 / 2 : ℝ) * dotProduct g (Matrix.toEuclideanLin G⁻¹ g) := by
          rw [dotProduct_comm]

end

variable {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)

/-- The centered objective of a positive-definite matrix is one half of the squared ellipsoid norm. -/
theorem objective_eq_half_ellipsoidNorm_sq
    (hG : G.PosDef) (z : EuclideanSpace ℝ (Fin n)) :
    quadraticObjective G 0 0 z = (1 / 2 : ℝ) * (ellipsoidNorm G z) ^ (2 : ℕ) := by
  have hquad_nonneg : 0 ≤ z.ofLp ⬝ᵥ (G *ᵥ z.ofLp) := by
    by_cases hz : z = 0
    · subst hz
      simp
    · exact (hG.dotProduct_mulVec_pos (x := z.ofLp) (by simpa using hz)).le
  -- Rewrite the objective and the ellipsoid norm to the same quadratic form, then square the
  -- square root back to the identity `2 (quadraticObjective G 0 0) = ‖z‖_G^2`.
  calc
    quadraticObjective G 0 0 z = (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (G *ᵥ z.ofLp)) := by
      simp [quadraticObjective_apply, Matrix.toLpLin_apply]
    _ = (1 / 2 : ℝ) * (Real.sqrt (z.ofLp ⬝ᵥ (G *ᵥ z.ofLp))) ^ (2 : ℕ) := by
      rw [Real.sq_sqrt hquad_nonneg]
    _ = (1 / 2 : ℝ) * (ellipsoidNorm G z) ^ (2 : ℕ) := by
      rw [ellipsoidNorm_eq_sqrt_dotProduct_mulVec]

end Matrix.CenteredQuadratic
