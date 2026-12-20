/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.QuadraticRegularization
public import Mathlib.Analysis.Calculus.Gradient.Basic
import ReasLib.Analysis.Calculus.Gradient.Add
import ReasLib.Analysis.Calculus.Gradient.Quadratic
import ReasLib.Analysis.Calculus.Gradient.Optimality
import ReasLib.Analysis.Convex.StrongConvex
import ReasLib.Analysis.Convex.StrongConvex.Seminorm

/-!
# Optimality for quadratic regularization

Adding `(δ / 2) ‖x - x₀‖²` to an objective adds `δ • (x - x₀)`
to its gradient. At a differentiable global minimizer of the regularized
objective the resulting gradient vanishes.

For a convex objective and positive regularization parameter, the sum
of the squared distances from a regularized minimizer to the center
and to an original minimizer is at most the squared distance between
the center and the original minimizer.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 2.
-/

public section

open scoped Gradient

section GradientOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace ReasLib.Analysis.Convex

/-- If `f` has gradient `g` at `x`, its quadratic regularization centered at `x0` has gradient
`g + δ • (x - x0)` there. -/
theorem hasGradientAt_quadraticallyRegularizedObjective
    {f : E → ℝ} {g x : E} (hf : HasGradientAt f g x) (δ : ℝ) (x0 : E) :
    HasGradientAt (quadraticallyRegularizedObjective f δ x0) (g + δ • (x - x0)) x := by
  have hscale : (2 : ℝ) * (δ / 2) = δ := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ δ two_ne_zero]
  have hpenalty := hasGradientAt_const_mul_norm_sub_sq (δ / 2) x0 x
  rw [hscale] at hpenalty
  rw [funext (quadraticallyRegularizedObjective_apply f δ x0)]
  exact hf.add hpenalty

end ReasLib.Analysis.Convex

/-- At a global minimizer `xδStar` of `x ↦ f x + (δ / 2) * ‖x - x0‖²` where `f` is
differentiable, the gradient of `f` balances the centered quadratic penalty:
`∇ f xδStar + δ • (xδStar - x0) = 0`. -/
theorem gradient_add_quadratic_regularization_eq_zero_of_isMinOn
    (f : E → ℝ) (δ : ℝ) (x0 xδStar : E)
    (hf_diff : DifferentiableAt ℝ f xδStar)
    (hxδStar : IsMinOn (quadraticallyRegularizedObjective f δ x0) Set.univ xδStar) :
    ∇ f xδStar + δ • (xδStar - x0) = 0 := by
  have hregularized :=
    ReasLib.Analysis.Convex.hasGradientAt_quadraticallyRegularizedObjective
      hf_diff.hasGradientAt δ x0
  have hstationary :=
    IsMinOn.hasGradientAt_zero_of_differentiableAt hregularized.differentiableAt hxδStar
  exact hregularized.unique hstationary

end GradientOptimality

namespace ReasLib.Analysis.Convex

section DistanceEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Let `xStar` globally minimize a convex function `f` on a real inner-product space, and let
`xDeltaStar` globally minimize its quadratic regularization centered at `x0` with `δ > 0`.
The sum of the squared distances from `xDeltaStar` to `x0` and to `xStar` is at most
the squared distance from `x0` to `xStar`.

The regularized objective is `δ`-strongly convex. Its quadratic growth at `xDeltaStar`,
together with `f xStar ≤ f xDeltaStar`, gives the distance estimate. -/
theorem regularized_minimizer_sqdist_add_sqdist_le
    (f : E → ℝ) (hf_conv : ConvexOn ℝ Set.univ f)
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar)
    (x0 xDeltaStar : E) {δ : ℝ} (hδ : 0 < δ)
    (hxDeltaStar : IsMinOn (quadraticallyRegularizedObjective f δ x0) Set.univ xDeltaStar) :
    ‖xDeltaStar - x0‖ ^ 2 + ‖xDeltaStar - xStar‖ ^ 2 ≤ ‖x0 - xStar‖ ^ 2 := by
  have hstrong : StrongConvexOn Set.univ δ (quadraticallyRegularizedObjective f δ x0) := by
    rw [funext (quadraticallyRegularizedObjective_apply f δ x0)]
    exact hf_conv.strongConvexOn_add_quadratic δ x0
  have hgrowth := hstrong.quadratic_growth_of_isMinOn hxDeltaStar xStar
  have hmin : f xStar ≤ f xDeltaStar := hxStar (Set.mem_univ xDeltaStar)
  have hcomparison :
      f xDeltaStar + ((δ / 2) * ‖xDeltaStar - x0‖ ^ 2 +
        (δ / 2) * ‖xDeltaStar - xStar‖ ^ 2) ≤
      f xStar + (δ / 2) * ‖x0 - xStar‖ ^ 2 := by
    simpa only [quadraticallyRegularizedObjective_apply, add_assoc,
      norm_sub_rev xStar xDeltaStar, norm_sub_rev xStar x0] using hgrowth
  have hpenalty :
      (δ / 2) * ‖xDeltaStar - x0‖ ^ 2 + (δ / 2) * ‖xDeltaStar - xStar‖ ^ 2 ≤
        (δ / 2) * ‖x0 - xStar‖ ^ 2 :=
    (add_le_add_iff_left (f xStar)).mp ((add_le_add hmin le_rfl).trans hcomparison)
  rw [← mul_add] at hpenalty
  exact le_of_mul_le_mul_left hpenalty (half_pos hδ)

/-- Let `xStar` globally minimize a convex function `f` on a real inner-product space, and let
`xDeltaStar` globally minimize its quadratic regularization centered at `x0` with `δ > 0`.
If the closed ball centered at `x0` with radius `R0` contains `xStar`, it also contains
`xDeltaStar`. Discarding the second term of the squared-distance estimate and comparing
the nonnegative norms bounds the distance to `xDeltaStar` by the distance to `xStar`. -/
theorem regularized_minimizer_norm_le
    (f : E → ℝ) (hf_conv : ConvexOn ℝ Set.univ f)
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar)
    (x0 xDeltaStar : E) {δ : ℝ} (hδ : 0 < δ)
    (hxDeltaStar : IsMinOn (quadraticallyRegularizedObjective f δ x0) Set.univ xDeltaStar)
    {R0 : ℝ} (hR0 : ‖x0 - xStar‖ ≤ R0) :
    ‖xDeltaStar - x0‖ ≤ R0 := by
  have hsq : ‖xDeltaStar - x0‖ ^ 2 ≤ ‖x0 - xStar‖ ^ 2 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans
      (regularized_minimizer_sqdist_add_sqdist_le f hf_conv xStar hxStar x0 xDeltaStar hδ hxDeltaStar)
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans hR0

end DistanceEstimates

end ReasLib.Analysis.Convex
