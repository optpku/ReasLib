/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Symmetric rank-one quasi-Newton updates

The inverse SR1 update adds the outer product of the residual `r = s - H y`
with itself, divided by `rᵀ y`. The correction preserves symmetry and
enforces the inverse secant equation when the denominator is nonzero.
Exchanging the displacement and gradient difference gives the Hessian form.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 5.
-/

public section

namespace SR1

variable {ι : Type*}

/-- The SR1 residual is the difference `s - H y` between the desired secant image
and the current Euclidean matrix action on `y`. -/
@[expose] noncomputable def residual [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (y s : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  s - Matrix.toEuclideanLin H y

private theorem inner_eq_dotProduct [Fintype ι] (r y : EuclideanSpace ℝ ι) :
    inner ℝ r y = dotProduct r y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- The inverse SR1 correction is the standard-basis matrix of the rank-one operator
formed from the residual `r = s - H y` and scaled by the reciprocal of `inner ℝ r y`.
It is zero when that inner product vanishes. -/
@[expose] noncomputable def inverseCorrection [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (y s : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  let r := residual H y s
  Matrix.toEuclideanLin.symm
    (((inner ℝ r y)⁻¹ • InnerProductSpace.rankOne ℝ r r).toLinearMap)

/-- In standard coordinates, the inverse SR1 correction is the residual's self outer
product scaled by the reciprocal of its dot product with `y`. This holds also when the
dot product is zero. -/
theorem inverseCorrection_eq_outerProduct [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (y s : EuclideanSpace ℝ ι) :
    inverseCorrection H y s =
      (dotProduct (residual H y s) y)⁻¹ •
        Matrix.vecMulVec (residual H y s) (residual H y s) := by
  dsimp only [inverseCorrection]
  simp only [ContinuousLinearMap.toLinearMap_smul, map_smul,
    InnerProductSpace.symm_toEuclideanLin_rankOne, inner_eq_dotProduct, star_trivial]

/-- The symmetric rank-one (SR1) inverse-Hessian update adds the self outer product
of the residual scaled by the reciprocal of its dot product with `y`.
The correction is zero when the dot product is zero. -/
@[expose] noncomputable def update [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  H + (dotProduct (residual H y s) y)⁻¹ •
    Matrix.vecMulVec (residual H y s) (residual H y s)

/-- The explicit residual rank-one correction formula for the inverse-form SR1 update. -/
theorem update_def [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    update H s y =
      H + (dotProduct (residual H y s) y)⁻¹ •
        Matrix.vecMulVec (residual H y s) (residual H y s) := rfl

/-- The Hessian SR1 update applies the inverse residual formula with the step and
gradient-difference vectors exchanged. -/
@[expose] noncomputable def hessianUpdate [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  update B y s

/-- Hessian SR1 adds the self outer product of the residual `r = y - B s`
scaled by the reciprocal of `rᵀs`. -/
theorem hessianUpdate_def [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    hessianUpdate B s y =
      let r := y - Matrix.toEuclideanLin B s
      B + (dotProduct r s)⁻¹ • Matrix.vecMulVec r r := rfl

/-- Exchanging the step and gradient-difference vectors in the Hessian SR1 update
recovers the inverse SR1 update, with its direct residual `s - H y`. -/
theorem hessianUpdate_swap_eq_update [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    hessianUpdate H y s = update H s y := rfl

/-- The normalized self outer product sends `y` to `r` when their dot product is nonzero. -/
private lemma correction_apply [Fintype ι] [DecidableEq ι]
    (r y : EuclideanSpace ℝ ι) (hdenom : dotProduct r y ≠ 0) :
    Matrix.toEuclideanLin ((dotProduct r y)⁻¹ • Matrix.vecMulVec r r) y = r := by
  apply WithLp.ofLp_injective 2
  simp only [Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul,
    inv_mul_cancel₀ hdenom, one_smul]

/-- The inverse SR1 correction sends `y` to the residual `s - H y` when their
inner product is nonzero. -/
theorem inverseCorrection_apply [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} {y s : EuclideanSpace ℝ ι}
    (hdenom : inner ℝ (s - H.toEuclideanLin y) y ≠ 0) :
    (inverseCorrection H y s).toEuclideanLin y = s - H.toEuclideanLin y := by
  rw [inverseCorrection_eq_outerProduct]
  exact correction_apply (residual H y s) y (by
    simpa only [residual, inner_eq_dotProduct] using hdenom)

/-- The self outer product `r rᵀ` is symmetric. -/
private lemma isSymm_vecMulVec_self (r : EuclideanSpace ℝ ι) :
    (Matrix.vecMulVec r r).IsSymm :=
  Matrix.transpose_vecMulVec r r

/-- The inverse-form SR1 update sends `y` to `s` when the dot product of the
residual `s - H y` with `y` is nonzero. -/
theorem update_secant [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι)
    (hdenom : dotProduct (residual H y s) y ≠ 0) :
    (update H s y).toEuclideanLin y = s := by
  rw [update_def, map_add, LinearMap.add_apply, correction_apply _ _ hdenom, residual]
  rw [add_comm, sub_add_cancel]

/-- Adding the inverse SR1 correction to `H` enforces the secant equation
`(H + inverseCorrection H y s) y = s` when the residual's inner product with `y`
is nonzero. -/
theorem add_inverseCorrection_secant [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (y s : EuclideanSpace ℝ ι)
    (hdenom : inner ℝ (s - H.toEuclideanLin y) y ≠ 0) :
    (H + inverseCorrection H y s).toEuclideanLin y = s := by
  rw [inverseCorrection_eq_outerProduct, ← update_def]
  exact update_secant H s y (by simpa only [residual, inner_eq_dotProduct] using hdenom)

/-- The SR1 update of a symmetric inverse-Hessian approximation is symmetric. -/
theorem update_isSymm [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (s y : EuclideanSpace ℝ ι) :
    (update H s y).IsSymm := by
  rw [update_def]
  exact hH.add ((isSymm_vecMulVec_self (residual H y s)).smul ((dotProduct (residual H y s) y)⁻¹))

end SR1
