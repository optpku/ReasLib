/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Spectrum

/-!
# Cubic regularization measures

The cubic-regularization decrement is `L` times the gradient norm divided
by the square of the infimum of the real Hessian spectrum. It is nonnegative
for nonnegative `L`. The local optimality measure is the maximum of the
square root of the scaled gradient norm and the scaled negative spectral
infimum, so it bounds each term individually.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 4, Section 4.1.
-/

@[expose] public section

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The cubic-regularization decrement at `xk` is `L` times the norm of the gradient of `f`
divided by the square of the infimum of the real Hessian spectrum. The usual setting is a
twice continuously differentiable objective and a positive parameter `L`. -/
def cubicRegularizationDelta (f : E → ℝ) (xk : E) (L : ℝ) : ℝ :=
  L * ‖gradient f xk‖ / (hessianLeastEigenvalue f xk) ^ 2

/-- The cubic-regularization decrement equals `L` times the gradient norm at `xk` divided by
the square of the least Hessian spectral value at `xk`. -/
@[simp] theorem cubicRegularizationDelta_def (f : E → ℝ) (xk : E) (L : ℝ) :
    cubicRegularizationDelta f xk L =
      L * ‖gradient f xk‖ / (hessianLeastEigenvalue f xk) ^ 2 :=
  rfl

/-- The cubic-regularization decrement is nonnegative for a nonnegative scale `L`,
since it is `L` times a gradient norm divided by a square. -/
theorem cubicRegularizationDelta_nonneg (L : ℝ) (f : E → ℝ) (x : E) (hL : 0 ≤ L) :
    0 ≤ cubicRegularizationDelta f x L := by
  rw [cubicRegularizationDelta_def]
  exact div_nonneg (mul_nonneg hL (norm_nonneg _)) (sq_nonneg _)
