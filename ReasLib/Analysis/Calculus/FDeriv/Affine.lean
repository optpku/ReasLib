/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Affine
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Fréchet derivatives after affine precomposition

If `f` is differentiable at `φ x` and `φ` is a continuous affine map, the
Fréchet derivative of `f ∘ φ` at `x` is the derivative of `f` at `φ x`
composed with the continuous linear part of `φ`.
-/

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
