/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lipschitz gradients and bounded Hessians

A differentiable gradient on a real Hilbert space is globally `L`-Lipschitz
exactly when the Hessian operator norm is at most `L` everywhere. The mean
value inequality gives Lipschitz continuity from the uniform bound, and a
Lipschitz constant bounds the derivative at each point. The equivalence
applies in particular to twice continuously differentiable functions.
-/

public section

open scoped Gradient

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {L : NNReal} {f : E → ℝ}

/-- If the gradient of a real-valued function on a real Hilbert space is differentiable and
the Hessian has operator norm at most `L` everywhere, then the gradient is globally
`L`-Lipschitz by the mean value inequality. -/
theorem lipschitzWith_gradient_of_norm_hessian_le
    (hgrad : Differentiable ℝ (∇ f))
    (hbound : ∀ x : E, ‖hessian f x‖ ≤ (L : ℝ)) :
    LipschitzWith L (∇ f) := by
  refine lipschitzWith_of_nnnorm_fderiv_le hgrad ?_
  intro x
  apply NNReal.coe_le_coe.mp
  simpa only [hessian_def, coe_nnnorm] using hbound x

/-- A differentiable gradient is globally `L`-Lipschitz if and only if the Hessian has
operator norm at most `L` at every point. The forward implication bounds the Fréchet
derivative of the gradient by its Lipschitz constant. -/
theorem lipschitzWith_gradient_iff_norm_hessian_le
    (hgrad : Differentiable ℝ (∇ f)) :
    LipschitzWith L (∇ f) ↔ ∀ x : E, ‖hessian f x‖ ≤ (L : ℝ) := by
  constructor
  · intro hlip x
    simpa only [hessian_def] using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hlip
  · exact lipschitzWith_gradient_of_norm_hessian_le hgrad

/-- A twice continuously differentiable real-valued function on a real Hilbert space
has a differentiable gradient. The inverse Riesz isomorphism takes the `C¹` Fréchet
derivative to the `C¹` gradient. -/
theorem ContDiff.differentiable_gradient_of_two
    (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (∇ f) := by
  intro x
  exact hf.contDiffAt.differentiableAt_gradient_of_two

/-- For a twice continuously differentiable real-valued function on a real Hilbert space,
the gradient is globally `L`-Lipschitz if and only if the Hessian has operator norm at
most `L` everywhere. -/
theorem ContDiff.lipschitzWith_gradient_iff_norm_hessian_le
    (hf : ContDiff ℝ 2 f) :
    LipschitzWith L (∇ f) ↔ ∀ x : E, ‖hessian f x‖ ≤ (L : ℝ) :=
  _root_.lipschitzWith_gradient_iff_norm_hessian_le hf.differentiable_gradient_of_two
