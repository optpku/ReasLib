/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.InverseUpdate.QuadraticForm
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The inverse DFP update in Euclidean coordinates

The update to an inverse Hessian approximation `H` adds the outer product of
the step `s` divided by `sᵀ y` and subtracts the outer product of `H y` divided
by `yᵀ H y`, where `y` is the change in gradient. For symmetric `H`, the
formula agrees with the inverse DFP update on finite-index matrices.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

@[expose] public section

/-- The column-form inverse DFP update in Euclidean coordinates, using the self
outer product of the column H y in the subtractive correction. -/
noncomputable def dfpInverseUpdate {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (s y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  H + (dotProduct s y)⁻¹ • Matrix.vecMulVec s s -
    (dotProduct y (H.mulVec y))⁻¹ • Matrix.vecMulVec (H.mulVec y) (H.mulVec y)

/-- For symmetric initial data, the Euclidean column formula agrees with the
finite-index inverse DFP update. -/
theorem dfpInverseUpdate_eq_of_isSymm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (s y : EuclideanSpace ℝ (Fin n)) :
    dfpInverseUpdate H s y = Matrix.inverseDFPUpdate H s.ofLp y.ofLp :=
  (Matrix.inverseDFPUpdate_eq_of_isSymm hH s.ofLp y.ofLp).symm
