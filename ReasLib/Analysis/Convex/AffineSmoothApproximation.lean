/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SmoothApproximation

/-!
# Smooth approximation of an affine norm

The radial smoothing of `x ↦ ‖A x + b‖` replaces the norm by
`√(‖A x + b‖² + μ²) - μ`. When the target is a proper real inner-product space and
`μ > 0`, this gives a smooth convex approximation from below with uniform error at
most `μ` and derivative Lipschitz constant `‖A‖² / μ` in operator norm.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u v

section

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The affine norm `x ↦ ‖A x + b‖` associated to a continuous linear map `A` and translation `b`. -/
def affine_norm (A : E →L[ℝ] F) (b : F) : E → ℝ :=
  fun x ↦ ‖A x + b‖

/-- The radial smoothing of the affine norm, given by `x ↦ √(‖A x + b‖² + μ²) - μ`. -/
def affine_norm_smooth_approximation (A : E →L[ℝ] F) (b : F) (μ : PosReal) :
    E → ℝ :=
  fun x ↦ norm_smooth_approximation μ (A x + b)

/-- Evaluating the affine radial smoothing yields its square-root formula. -/
@[simp] theorem affine_norm_smooth_approximation_apply
    (A : E →L[ℝ] F) (b : F) (μ : PosReal) (x : E) :
    affine_norm_smooth_approximation A b μ x =
      Real.sqrt (‖A x + b‖ ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) - μ := by
  simp [affine_norm_smooth_approximation]

end

section

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [ProperSpace F]

/-- The affine radial smoothing is a nonnegative-parameter smooth approximation of the affine norm with parameters `(‖A‖₊², 1)`. -/
theorem affine_norm_smooth_approximation_is_smooth_approximation
    (A : E →L[ℝ] F) (b : F) (μ : PosReal) :
    IsSmoothApproximationNonneg
      (affine_norm A b)
      (affine_norm_smooth_approximation A b μ)
      (‖A‖₊ ^ (2 : ℕ))
      1
      μ := by
  have h1 : PosReal.toNNReal (1 : PosReal) = (1 : NNReal) := by
    ext
    rfl
  simpa only [affine_norm, affine_norm_smooth_approximation, h1, one_mul] using!
    (norm_smooth_approximation_is_smooth_approximation μ).toNonneg.precompose_linearMap_add A b

end
