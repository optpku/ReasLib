/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Affine

/-!
# Gradients of continuous affine functionals

A continuous affine functional on a real Hilbert space has constant gradient,
given by the Riesz representative of its continuous linear part. It follows that
the functional is continuously differentiable and its gradient is globally
`0`-Lipschitz. The same conclusions are recorded for `x ↦ α + ⟪a, x⟫`.
-/

public section

open scoped Gradient

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace ContinuousAffineMap

/-- The gradient of a real-valued continuous affine functional is constant on a real Hilbert space, with
value the inverse Riesz image of its linear part. -/
theorem gradient_eq (f : E →ᴬ[ℝ] ℝ) :
    ∇ (f : E → ℝ) = fun _ : E ↦ (InnerProductSpace.toDual ℝ E).symm f.contLinear :=
  _root_.gradient_eq fun _ ↦ f.hasFDerivAt.hasGradientAt

/-- A real-valued continuous affine functional is `C¹` and has globally `0`-Lipschitz gradient. -/
theorem contDiff_one_and_gradient_lipschitz_zero (f : E →ᴬ[ℝ] ℝ) :
    ContDiff ℝ 1 (f : E → ℝ) ∧ LipschitzWith 0 (∇ (f : E → ℝ)) := by
  refine ⟨f.contDiff, ?_⟩
  rw [f.gradient_eq]
  exact LipschitzWith.const ((InnerProductSpace.toDual ℝ E).symm f.contLinear)

end ContinuousAffineMap

/-- On a real Hilbert space, the affine function `x ↦ α + ⟪a, x⟫` is `C¹` and its gradient
is globally `0`-Lipschitz. This function is the translate by the constant `α` of the continuous
linear functional given by the inner product with `a`. -/
theorem contDiff_one_and_gradient_lipschitz_zero_const_add_inner (α : ℝ) (a : E) :
    ContDiff ℝ 1 (fun x : E ↦ α + inner ℝ a x) ∧
      LipschitzWith 0 (∇ (fun x : E ↦ α + inner ℝ a x)) := by
  let f : E →ᴬ[ℝ] ℝ :=
    (innerSL ℝ a).toContinuousAffineMap +ᵥ ContinuousAffineMap.const ℝ E α
  have hf : (f : E → ℝ) = fun x : E ↦ α + inner ℝ a x := by
    funext x
    change inner ℝ a x + α = α + inner ℝ a x
    exact add_comm _ _
  simpa only [hf] using f.contDiff_one_and_gradient_lipschitz_zero
