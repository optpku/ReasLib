module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric

public section

namespace SR1

variable {ι : Type*}

/-- The SR1 residual is the difference `s - H y` between the desired secant image
and the current Euclidean matrix action on `y`. -/
@[expose] noncomputable def residual [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (y s : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  s - Matrix.toEuclideanLin H y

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

/-- The normalized self outer product sends `y` to `r` when their dot product is nonzero. -/
private lemma correction_apply [Fintype ι] [DecidableEq ι]
    (r y : EuclideanSpace ℝ ι) (hdenom : dotProduct r y ≠ 0) :
    Matrix.toEuclideanLin ((dotProduct r y)⁻¹ • Matrix.vecMulVec r r) y = r := by
  apply WithLp.ofLp_injective 2
  simp only [Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul,
    inv_mul_cancel₀ hdenom, one_smul]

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

/-- The SR1 update of a symmetric inverse-Hessian approximation is symmetric. -/
theorem update_isSymm [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (s y : EuclideanSpace ℝ ι) :
    (update H s y).IsSymm := by
  rw [update_def]
  exact hH.add ((isSymm_vecMulVec_self (residual H y s)).smul ((dotProduct (residual H y s) y)⁻¹))

end SR1
