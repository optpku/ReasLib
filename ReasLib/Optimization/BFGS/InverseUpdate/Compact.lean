/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.BFGS.InverseUpdate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The compact inverse BFGS update

The compact matrix formula sandwiches the inverse Hessian approximation
between two rank-one modifications of the identity and adds a rank-one
term. It agrees with the operator inverse BFGS update. When the two
secant vectors coincide and are nonzero, the updated quadratic form
splits into the original quadratic form on the orthogonal residual and
the squared norm of the projection onto the common direction.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

@[expose] public section

noncomputable section

variable {n : ℕ}

/-- The inverse-Hessian BFGS update in the compact
form
`(1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y) * H *
    (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s) +
  (dotProduct s y)⁻¹ • Matrix.vecMulVec s s`.
The secant equation assumes `dotProduct s y ≠ 0` when proving the quasi-Newton property
of this matrix. -/
def bfgsInverseUpdate (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y) * H *
      (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s) +
    (dotProduct s y)⁻¹ • Matrix.vecMulVec s s

/-- The compact coordinate formula agrees with the operator BFGS inverse update. -/
theorem bfgsInverseUpdate_eq_inverseUpdate (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    bfgsInverseUpdate H s y = BFGS.inverseUpdate H y s :=
  (BFGS.inverseUpdate_eq_compactForm H s y).symm
open scoped Matrix

/-- For a Hermitian base matrix and a direction of nonzero squared length, the
compact BFGS self-update quadratic form splits into the base quadratic form of
the orthogonal residual and the projection energy onto the direction. -/
theorem BFGS.inverseUpdate_self_quadraticForm
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r x : EuclideanSpace ℝ (Fin n))
    (hrr : dotProduct r r ≠ 0) :
    let z := x - (dotProduct r x / dotProduct r r) • r
    dotProduct x ((bfgsInverseUpdate R r r).mulVec x) =
      dotProduct z (R.mulVec z) + (dotProduct r x)^2 / dotProduct r r := by
  let z := x - (dotProduct r x / dotProduct r r) • r
  have hRsymm : R.IsSymm := by
    simpa [Matrix.isHermitian_iff_isSymm] using hR
  have hyH : r ᵥ* R = R *ᵥ r := by
    -- The row-vector action of `rᵀ` agrees with the column-vector action of `R` by symmetry.
    simpa [hRsymm.eq] using Matrix.vecMul_transpose R r
  have hxy : dotProduct r (R.mulVec x) = dotProduct x (R.mulVec r) := by
    -- Symmetry lets us swap the `R` action between the two slots of the quadratic form.
    simpa [hRsymm.eq, dotProduct_comm] using Matrix.dotProduct_transpose_mulVec R r x
  have hLhs :
      dotProduct x ((bfgsInverseUpdate R r r).mulVec x) =
        dotProduct x (R.mulVec x)
          + ((1 + dotProduct r (R.mulVec r) / dotProduct r r) * (dotProduct r r)⁻¹) *
              (dotProduct r x)^2
          - 2 * (dotProduct r r)⁻¹ * dotProduct r x * dotProduct x (R.mulVec r) := by
    -- Expand the BFGS update once and evaluate the resulting rank-one terms on `x`.
    rw [bfgsInverseUpdate_eq_inverseUpdate, BFGS.inverseUpdate_eq_expandedForm]
    rw [Matrix.vecMulVec_mul, hyH, Matrix.mul_vecMulVec]
    simp [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_comm, pow_two]
    ring_nf
  have hRhs :
      dotProduct z (R.mulVec z) + (dotProduct r x)^2 / dotProduct r r =
        dotProduct x (R.mulVec x)
          + ((1 + dotProduct r (R.mulVec r) / dotProduct r r) * (dotProduct r r)⁻¹) *
              (dotProduct r x)^2
          - 2 * (dotProduct r r)⁻¹ * dotProduct r x * dotProduct x (R.mulVec r) := by
    -- Expand the quadratic form of the orthogonal residual and collect the projection term.
    have hMul :
        R.mulVec z = R.mulVec x - (dotProduct r x / dotProduct r r) • R.mulVec r := by
      simpa [z, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congrArg WithLp.ofLp
          ((Matrix.toEuclideanLin R).map_sub x ((dotProduct r x / dotProduct r r) • r))
    calc
      dotProduct z (R.mulVec z) + (dotProduct r x)^2 / dotProduct r r
          = dotProduct z
              (R.mulVec x - (dotProduct r x / dotProduct r r) • R.mulVec r)
              + (dotProduct r x)^2 / dotProduct r r := by
                rw [hMul]
      _ = dotProduct x (R.mulVec x)
            - (dotProduct r x / dotProduct r r) * dotProduct x (R.mulVec r)
            - (dotProduct r x / dotProduct r r) * dotProduct r (R.mulVec x)
            + (dotProduct r x / dotProduct r r) ^ (2 : ℕ) * dotProduct r (R.mulVec r)
            + (dotProduct r x)^2 / dotProduct r r := by
              simp [z, dotProduct_sub, dotProduct_smul, pow_two, dotProduct_comm]
              ring_nf
      _ = dotProduct x (R.mulVec x)
            - 2 * (dotProduct r x / dotProduct r r) * dotProduct x (R.mulVec r)
            + (dotProduct r x / dotProduct r r) ^ (2 : ℕ) * dotProduct r (R.mulVec r)
            + (dotProduct r x)^2 / dotProduct r r := by
              rw [hxy]
              ring_nf
      _ = dotProduct x (R.mulVec x)
            + ((1 + dotProduct r (R.mulVec r) / dotProduct r r) * (dotProduct r r)⁻¹) *
                (dotProduct r x)^2
            - 2 * (dotProduct r r)⁻¹ * dotProduct r x * dotProduct x (R.mulVec r) := by
              field_simp [hrr]
              ring_nf
  -- The expanded BFGS quadratic form and the projected quadratic form are now identical.
  exact hLhs.trans hRhs.symm


end
