module

public import ReasLib.Optimization.BFGS.InverseUpdate

public section

namespace BFGS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inverse BFGS update uses the column and row secant residuals for an
arbitrary initial matrix. The equality includes zero curvature under totalized inversion. -/
theorem inverseUpdate_eq_twoResidualForm
    (H : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    inverseUpdate H y s =
      let r := s - Matrix.toEuclideanLin H y
      let q := s.ofLp - Matrix.vecMul y H
      H + (dotProduct s y)⁻¹ • (Matrix.vecMulVec r s + Matrix.vecMulVec s q) -
        (dotProduct r y * (dotProduct s y)⁻¹ * (dotProduct s y)⁻¹) •
          Matrix.vecMulVec s s := by
  rw [inverseUpdate_eq_expandedForm]
  by_cases hsy : dotProduct s y = 0
  · simp [hsy]
  · ext i j
    simp [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, sub_eq_add_neg, div_eq_mul_inv]
    rw [dotProduct_comm]
    field_simp [hsy]
    ring_nf

end BFGS
