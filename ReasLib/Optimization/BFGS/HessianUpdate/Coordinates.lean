/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.BFGS.InverseUpdate.Compact
public import ReasLib.Optimization.DFP.HessianUpdate
public import ReasLib.Optimization.Broyden.RankOne

/-!
# Coordinate formulas for BFGS and DFP updates

The BFGS Hessian update is a rank-two correction that sends the step
`s` to the gradient difference `y` when its two denominators are nonzero.
The inverse update sends `y` to `s` under nonzero secant curvature and
admits an expanded formula and, for symmetric matrices, a residual
formula. Exchanging the secant vectors in the inverse update gives the
DFP Hessian update and its corresponding secant and residual identities.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

@[expose] public noncomputable section
variable {n : ℕ}

/-- Helper for Chapter05 Definition 5.1-extra-4: the BFGS Hessian update is
`B + (dotProduct y s)⁻¹ • Matrix.vecMulVec y y -
  (dotProduct s (B.mulVec s))⁻¹ • (B * Matrix.vecMulVec s s * B)`.
The source later assumes `dotProduct y s ≠ 0` and `dotProduct s (B.mulVec s) ≠ 0`
when proving the quasi-Newton property of this matrix. -/
def bfgsHessianUpdate (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  B + (dotProduct y s)⁻¹ • Matrix.vecMulVec y y -
    (dotProduct s (Matrix.toEuclideanLin B s))⁻¹ • (B * Matrix.vecMulVec s s * B)

private theorem bfgsHessianUpdate_eq_update (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    bfgsHessianUpdate B s y = BFGS.update B s y :=
  (BFGS.update_eq_rankTwoForm B s y).symm

/-- Helper for Chapter05 Definition 5.1-extra-4: if `B` is symmetric, then the Hessian-side
rank-one sandwich `B * (u uᵀ) * B` is the outer product of `B u` with itself. -/
lemma symmetricSandwich_eq_rankOneOfMulVec
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : Matrix.IsSymm B) (u : EuclideanSpace ℝ (Fin n)) :
    B * Matrix.vecMulVec u u * B =
      Matrix.vecMulVec (Matrix.toEuclideanLin B u) (Matrix.toEuclideanLin B u) := by
  exact hB.mul_vecMulVec_self_mul u

/-- The BFGS Hessian update satisfies the Hessian-form quasi-Newton equation `Bₖ₊₁ s = y`. -/
theorem bfgsHessianUpdate_mulVec
    (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n))
    (hys : dotProduct y s ≠ 0) (hBs : dotProduct s (Matrix.toEuclideanLin B s) ≠ 0) :
    Matrix.toEuclideanLin (bfgsHessianUpdate B s y) s = y := by
  rw [bfgsHessianUpdate_eq_update]
  exact BFGS.update_secant_of_denoms_ne B s y hys hBs

/-- The compact inverse BFGS update satisfies the secant equation. -/
theorem bfgsInverseUpdate_mulVec (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n))
    (hsy : dotProduct s y ≠ 0) : (bfgsInverseUpdate H s y).toEuclideanLin y = s := by
  rw [bfgsInverseUpdate_eq_inverseUpdate]
  apply BFGS.inverseUpdate_secant
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- The inverse-Hessian BFGS update also has the expanded H-form (5.1.47). -/
theorem bfgsInverseUpdate_eq_expandedForm
    (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    bfgsInverseUpdate H s y =
      H +
        ((1 + dotProduct y (Matrix.toEuclideanLin H y) / dotProduct s y) * (dotProduct s y)⁻¹) •
          Matrix.vecMulVec s s -
        (dotProduct s y)⁻¹ •
          (Matrix.vecMulVec s y * H + H * Matrix.vecMulVec y s) := by
  rw [bfgsInverseUpdate_eq_inverseUpdate]
  exact BFGS.inverseUpdate_eq_expandedForm H s y

/-- In the symmetric quasi-Newton setting, the inverse-Hessian BFGS update also has the
residual form (5.1.48). -/
theorem bfgsInverseUpdate_eq_residualForm
    (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) (hH : Matrix.IsSymm H) :
    bfgsInverseUpdate H s y =
      let r := s - Matrix.toEuclideanLin H y
      H + (dotProduct s y)⁻¹ • (Matrix.vecMulVec r s + Matrix.vecMulVec s r) -
        (dotProduct r y * (dotProduct s y)⁻¹ * (dotProduct s y)⁻¹) •
          Matrix.vecMulVec s s := by
  rw [bfgsInverseUpdate_eq_inverseUpdate]
  exact BFGS.inverseUpdate_eq_residualForm H s y hH

/-- Helper for Chapter05 Definition 5.1-extra-4: the DFP dual Hessian-form update obtained from
the
inverse-Hessian BFGS formula by exchanging `H ↔ B` and `s ↔ y` is
`(1 - (dotProduct y s)⁻¹ • Matrix.vecMulVec y s) * B *
    (1 - (dotProduct y s)⁻¹ • Matrix.vecMulVec s y) +
  (dotProduct y s)⁻¹ • Matrix.vecMulVec y y`.
The source later assumes `dotProduct y s ≠ 0` when proving the quasi-Newton property
of this matrix. -/
def dfpDualHessianUpdate (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  bfgsInverseUpdate B y s

/-- The DFP dual Hessian-form update is the exchanged `B`-form of `bfgsInverseUpdate`. -/
theorem dfpDualHessianUpdate_eq_bfgsInverseUpdate
    (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    dfpDualHessianUpdate B s y = bfgsInverseUpdate B y s := rfl

/-- The DFP dual Hessian-form update satisfies the Hessian-form quasi-Newton equation
`Bₖ₊₁ s = y`. -/
theorem dfpDualHessianUpdate_mulVec
    (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) (hys : dotProduct y s ≠ 0) :
    Matrix.toEuclideanLin (dfpDualHessianUpdate B s y) s = y := by
  rw [dfpDualHessianUpdate_eq_bfgsInverseUpdate, bfgsInverseUpdate_eq_inverseUpdate,
    ← DFP.update_eq_inverseUpdate_swap]
  exact DFP.update_secant_of_dotProduct_ne B s y hys

/-- In the symmetric quasi-Newton setting, the DFP dual Hessian-form update also has the
residual B-form (5.1.51). -/
theorem dfpDualHessianUpdate_eq_residualForm
    (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) (hB : Matrix.IsSymm B) :
    dfpDualHessianUpdate B s y =
      let r := y - Matrix.toEuclideanLin B s
      B + (dotProduct y s)⁻¹ • (Matrix.vecMulVec r y + Matrix.vecMulVec y r) -
        (dotProduct r s * (dotProduct y s)⁻¹ * (dotProduct y s)⁻¹) •
          Matrix.vecMulVec y y := by
  rw [dfpDualHessianUpdate_eq_bfgsInverseUpdate, bfgsInverseUpdate_eq_inverseUpdate,
    ← DFP.update_eq_inverseUpdate_swap]
  exact DFP.update_eq_residualForm B s y hB
