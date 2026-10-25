module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import ReasLib.Analysis.Normed.LinearMap

@[expose] public section

noncomputable section

universe u v

namespace LinearMap

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/- LinearMap.instNormFiniteDimensional: The canonical operator norm on `E →ₗ[ℝ] V`, induced from the associated continuous linear map
when the domain `E` is finite-dimensional. -/
#check (LinearMap.instNormFiniteDimensional : Norm (E →ₗ[ℝ] V))

/- LinearMap.norm_def: On a finite-dimensional real normed space, the norm of a linear map is the operator norm of
its associated continuous linear map. -/
#check (LinearMap.norm_def : ∀ A : E →ₗ[ℝ] V, ‖A‖ = ‖A.toContinuousLinearMap‖)

/- LinearMap.toContinuousLinearMap_norm: The operator norm of the associated continuous linear
map equals the norm of the linear map. -/
#check (LinearMap.toContinuousLinearMap_norm :
    ∀ A : E →ₗ[ℝ] V, ‖A.toContinuousLinearMap‖ = ‖A‖)

end

end LinearMap
