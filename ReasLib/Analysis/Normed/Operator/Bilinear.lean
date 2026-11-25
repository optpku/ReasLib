module

public import Mathlib.Analysis.Normed.Operator.Bilinear

public section

universe u v w

namespace ContinuousLinearMap

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {E₁ : Type v} {E₂ : Type w}
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]

/-- For a continuous linear map `A` into a strong dual, the norm of its transpose applied to
`u` is bounded by the operator norm of `A` times the norm of `u`.
Apply `ContinuousLinearMap.le_opNorm` to `A.flip` and use `ContinuousLinearMap.opNorm_flip`
to identify the operator norms. -/
theorem norm_flip_apply_le_opNorm
    (A : E₁ →L[𝕜] StrongDual 𝕜 E₂) (u : E₂) :
    ‖A.flip u‖ ≤ ‖A‖ * ‖u‖ := by
  simpa only [ContinuousLinearMap.opNorm_flip] using A.flip.le_opNorm u

end ContinuousLinearMap
