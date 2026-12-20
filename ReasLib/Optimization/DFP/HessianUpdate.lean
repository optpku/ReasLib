/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.QuasiNewton
public import ReasLib.Optimization.BFGS.InverseUpdate

/-!
# The DFP Hessian update

The direct DFP Hessian update is the inverse BFGS formula with the roles of the
displacement and gradient difference exchanged. It satisfies the secant
equation when their pairing is nonzero. The module gives an expanded
outer-product formula and, for a symmetric input matrix, a formula in terms
of the secant residual `y - B s`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

public section

namespace DFP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hessian DFP update is the inverse BFGS update with the step and
gradient-difference vectors exchanged. -/
theorem update_eq_inverseUpdate_swap (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    update B s y = BFGS.inverseUpdate B s y := by
  rw [update_def, BFGS.inverseUpdate_eq_compactForm, dotProduct_comm s y]

/-- The Hessian DFP update sends `s` to `y` whenever `yᵀs` is nonzero. -/
theorem update_secant_of_dotProduct_ne (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι)
    (hys : dotProduct y s ≠ 0) :
    Matrix.toEuclideanLin (update B s y) s = y := by
  rw [update_eq_inverseUpdate_swap]
  apply BFGS.inverseUpdate_secant
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- The Hessian DFP update expands into a self outer product of `y` and the two mixed
terms involving the left and right actions of `B` on `s`. -/
theorem update_eq_expandedForm
    (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    update B s y =
      B +
        ((1 + dotProduct s (Matrix.toEuclideanLin B s) / dotProduct y s) * (dotProduct y s)⁻¹) •
          Matrix.vecMulVec y y -
        (dotProduct y s)⁻¹ •
          (Matrix.vecMulVec y s * B + B * Matrix.vecMulVec s y) := by
  rw [update_eq_inverseUpdate_swap, BFGS.inverseUpdate_eq_expandedForm]

/-- For symmetric `B`, the Hessian DFP update has a residual formula in terms of
`r = y - B s` and `y`, including when `yᵀs = 0`. -/
theorem update_eq_residualForm
    (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) (hB : Matrix.IsSymm B) :
    update B s y =
      let r := y - Matrix.toEuclideanLin B s
      B + (dotProduct y s)⁻¹ • (Matrix.vecMulVec r y + Matrix.vecMulVec y r) -
        (dotProduct r s * (dotProduct y s)⁻¹ * (dotProduct y s)⁻¹) •
          Matrix.vecMulVec y y := by
  rw [update_eq_inverseUpdate_swap, BFGS.inverseUpdate_eq_residualForm B y s hB]

end DFP
