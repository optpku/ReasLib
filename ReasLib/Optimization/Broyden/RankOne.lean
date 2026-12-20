/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Broyden's rank-one secant update

The update adds the outer product of the secant residual and the
displacement, divided by the squared displacement norm. For a nonzero
displacement the new matrix satisfies the secant equation. Relative to
a reference matrix, the new error is the old error composed with
orthogonal projection away from the displacement, plus a rank-one term
from the reference secant residual.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

public section

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Broyden rank-one update
`B + (dotProduct s s)⁻¹ • Matrix.vecMulVec (y - Matrix.toEuclideanLin B s) s`. -/
@[expose] def broydenRankOneUpdate (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  B + (dotProduct s s)⁻¹ • Matrix.vecMulVec (y - Matrix.toEuclideanLin B s) s

/-- The rank-one Broyden correction adds the outer product of the secant residual and
the step, divided by the squared length of the step. -/
@[simp] theorem broydenRankOneUpdate_eq (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    broydenRankOneUpdate B s y =
      B + (dotProduct s s)⁻¹ • Matrix.vecMulVec (y - Matrix.toEuclideanLin B s) s := rfl

/-- If `s ≠ 0`, then `broydenRankOneUpdate B s y` satisfies the secant equation
`Matrix.toEuclideanLin (broydenRankOneUpdate B s y) s = y`. -/
theorem broydenRankOneUpdate_mulVec
    (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) (hs : s ≠ 0) :
    Matrix.toEuclideanLin (broydenRankOneUpdate B s y) s = y := by
  -- Expand the rank-one correction on `s`; the Gram denominator cancels because `s ≠ 0`.
  have hss : dotProduct s s ≠ 0 := by
    intro hzero
    exact hs <| by
      simpa using congrArg (WithLp.toLp 2) ((dotProduct_self_eq_zero).1 hzero)
  ext i
  simp [broydenRankOneUpdate_eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.vecMulVec_mulVec, sub_eq_add_neg]
  field_simp [hss]
  ring

namespace Broyden.RankOne

/-- Relative to a reference matrix `DF`, the Broyden update is the old matrix error projected
away from the step, plus the normalized outer product of the reference secant residual and the step. -/
theorem update_sub_eq
    (DF B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    broydenRankOneUpdate B s y - DF =
      (B - DF) *
          ((1 : Matrix ι ι ℝ) - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s) +
        (dotProduct s s)⁻¹ •
          Matrix.vecMulVec (y - Matrix.toEuclideanLin DF s) s := by
  let E : Matrix ι ι ℝ := B - DF
  calc
    broydenRankOneUpdate B s y - DF
        = E + (dotProduct s s)⁻¹ • Matrix.vecMulVec (y - Matrix.toEuclideanLin B s) s := by
            simp [broydenRankOneUpdate_eq, E, sub_eq_add_neg, add_assoc, add_left_comm,
              add_comm]
    _ = E + (dotProduct s s)⁻¹ •
          Matrix.vecMulVec ((y - Matrix.toEuclideanLin DF s) - Matrix.toEuclideanLin E s) s := by
            congr 2
            ext i
            simp [E, sub_eq_add_neg, add_assoc, add_left_comm]
    _ = (E * ((1 : Matrix ι ι ℝ) - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s)) +
          (dotProduct s s)⁻¹ • Matrix.vecMulVec (y - Matrix.toEuclideanLin DF s) s := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_vecMulVec]
            ext i j
            simp [Matrix.vecMulVec_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
              sub_eq_add_neg]
            ring
    _ = (B - DF) * ((1 : Matrix ι ι ℝ) - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s) +
          (dotProduct s s)⁻¹ • Matrix.vecMulVec (y - Matrix.toEuclideanLin DF s) s := by
            simp [E]

end Broyden.RankOne
