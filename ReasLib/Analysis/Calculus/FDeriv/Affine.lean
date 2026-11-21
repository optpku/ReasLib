module

public import Mathlib.Analysis.Calculus.FDeriv.Affine
public import Mathlib.Analysis.Calculus.FDeriv.Comp

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

namespace ContinuousAffineMap

/-- If an outer function is differentiable at the image point, its derivative after
precomposition by a continuous affine map is composed with the map's linear part. -/
theorem fderiv_comp (φ : E →ᴬ[𝕜] V) {f : V → W} {x : E}
    (hf : DifferentiableAt 𝕜 f (φ x)) :
    fderiv 𝕜 (fun z ↦ f (φ z)) x = (fderiv 𝕜 f (φ x)).comp φ.contLinear := by
  have hcomp : fderiv 𝕜 (f ∘ φ) x = (fderiv 𝕜 f (φ x)).comp φ.contLinear := by
    rw [_root_.fderiv_comp x hf φ.differentiableAt, φ.fderiv]
  simpa [Function.comp] using! hcomp

end ContinuousAffineMap
