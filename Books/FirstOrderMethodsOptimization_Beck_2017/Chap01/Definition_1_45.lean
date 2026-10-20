module

public import ReasLib.Analysis.Normed.LinearMap

@[expose] public section

noncomputable section

universe u v

namespace LinearMap

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (A : E →ₗ[ℝ] V) (x : E)

/- Definition 1.45: The norm of a linear transformation on a finite-dimensional real normed
space is the operator norm of its associated continuous linear map. -/
#check (LinearMap.norm_def : ∀ A : E →ₗ[ℝ] V, ‖A‖ = ‖A.toContinuousLinearMap‖)

/- LinearMap.norm_image_le: Every vector in the closed unit ball is sent to a vector whose
norm is bounded by the norm of the linear transformation. -/
#check (ContinuousLinearMap.unit_le_opNorm A.toContinuousLinearMap x :
    ‖x‖ ≤ 1 → ‖A x‖ ≤ ‖A‖)

/- LinearMap.norm_isGreatest_on_closedBall: The norm of a linear transformation is the greatest
norm of its values on the closed unit ball. -/
#check (LinearMap.norm_isGreatest_on_closedBall : ∀ A : E →ₗ[ℝ] V,
    IsGreatest ((fun x : E ↦ ‖A x‖) '' Metric.closedBall (0 : E) 1) ‖A‖)

/- LinearMap.exists_norm_le_one_eq_norm: A vector in the closed unit ball realizes the norm of
the linear transformation. -/
#check (LinearMap.exists_norm_le_one_eq_norm : ∀ A : E →ₗ[ℝ] V,
    ∃ x : E, ‖x‖ ≤ 1 ∧ ‖A‖ = ‖A x‖)

end

end LinearMap
