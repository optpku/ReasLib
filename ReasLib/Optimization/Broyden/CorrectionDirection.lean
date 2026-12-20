/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.BFGS.InverseUpdate.Compact
public import ReasLib.Optimization.DFP.InverseUpdate.ColumnFormula
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The inverse Broyden correction direction

For a symmetric inverse approximation `H`, the correction direction is the
difference of the normalized step and inverse-metric gradient difference,
scaled by the square root of the inverse-metric quadratic form. When the secant
pairing is nonzero and the quadratic form is positive, the inverse BFGS update
equals the inverse DFP update plus the outer product of this direction with itself.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

@[expose] public section

open Matrix
noncomputable section
variable {n : ℕ}

/-- The inverse-form Broyden correction vector
`v = (yᵀ H y)^(1 / 2) • ((sᵀ y)⁻¹ • s - (yᵀ H y)⁻¹ • H.mulVec y)` from `(5.2.5)`,
used below on the source denominator domain `dotProduct s y ≠ 0` and
`0 < dotProduct y (H.mulVec y)`. -/
def broydenClassDirection (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Real.sqrt (dotProduct y (H.mulVec y)) •
    ((dotProduct s y)⁻¹ • s - (dotProduct y (H.mulVec y))⁻¹ • H.toEuclideanLin y)

/-- Expansion of the inverse-form Broyden correction direction. -/
theorem broydenClassDirection_eq (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    broydenClassDirection H s y =
      Real.sqrt (dotProduct y (H.mulVec y)) •
        ((dotProduct s y)⁻¹ • s - (dotProduct y (H.mulVec y))⁻¹ • H.toEuclideanLin y) := by
  rfl

/-- The canonical inverse-Hessian BFGS update is the canonical DFP inverse update plus the
rank-one correction `v vᵀ` built from `broydenClassDirection H s y`. -/
theorem bfgsInverseUpdate_eq_dfpInverseUpdate_add_broydenClassDirection
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : Matrix.IsSymm H) (s y : EuclideanSpace ℝ (Fin n)) (hsy : dotProduct s y ≠ 0)
    (hyHy : 0 < dotProduct y (H.mulVec y)) :
    bfgsInverseUpdate H s y =
      dfpInverseUpdate H s y
        + Matrix.vecMulVec
            (broydenClassDirection H s y)
            (broydenClassDirection H s y) := by
  have hVecMul : Matrix.vecMul y H = H.toEuclideanLin y := by
    simpa [hH.eq] using Matrix.vecMul_transpose H y
  -- Expand both updates and the Broyden direction in coordinates; the remaining step is a
  -- scalar identity on the common outer-product basis.
  rw [bfgsInverseUpdate_eq_inverseUpdate, BFGS.inverseUpdate_eq_expandedForm]
  ext i j
  simp [dfpInverseUpdate, broydenClassDirection, hVecMul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMulVec_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, sub_eq_add_neg, div_eq_mul_inv]
  field_simp [hsy, hyHy.ne']
  simp [pow_two, Real.sq_sqrt (le_of_lt hyHy)]
  ring_nf

end
