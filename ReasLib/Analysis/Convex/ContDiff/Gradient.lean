/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ContDiff
public import ReasLib.Analysis.Convex.GradientMonotonicity

/-!
# Convexity and monotonicity of the gradient

For a real-valued function that is continuously differentiable on a convex
set in a real Hilbert space, convexity is equivalent to monotonicity of the
within-set gradient. Monotonicity means that the inner product of a
gradient difference with the corresponding point difference is nonnegative.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 2.
-/

public section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Q : Set E} {f : E → ℝ}

/-- On a convex set `Q`, a real-valued function is `C¹` and convex if and only if it is
continuously differentiable on `Q` and its within-set gradient is monotone there. -/
theorem convexC1On_iff_gradientWithinMonotoneOn
    (hQ : Convex ℝ Q) :
    ConvexC1On Q f ↔
      ContDiffOn ℝ 1 f Q ∧ GradientWithinMonotoneOn Q f := by
  constructor
  · intro hf
    have hf_diff : DifferentiableOn ℝ f Q :=
      (convexC1On_contDiffOn hf).differentiableOn_one
    refine ⟨convexC1On_contDiffOn hf, ?_⟩
    exact
      (convexOn_iff_gradientWithinMonotoneOn hQ hf_diff).mp (convexC1On_convexOn hf)
  · rintro ⟨hf_contDiff, hmono⟩
    have hf_diff : DifferentiableOn ℝ f Q := hf_contDiff.differentiableOn_one
    refine ⟨hf_contDiff, ?_⟩
    exact (convexOn_iff_gradientWithinMonotoneOn hQ hf_diff).mpr hmono
