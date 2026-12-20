/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.Convex.GradientModel
public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration

/-!
# Gradient steps as quadratic model minimizers

A gradient step of size `h > 0` globally minimizes the affine first-order model
at the current point plus `1 / (2 h)` times the squared displacement.
Completing the square centers the regularized model at the new iterate.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 1.
-/

public section

open scoped Gradient
open ReasLib.Analysis.Convex

universe u

namespace GradientDescent

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a positive constant stepsize `h`, the first gradient iterate globally minimizes the
affine first-order model of `f` at `xBar` with a centered quadratic penalty of curvature
`1 / h`. -/
theorem isMinOn_regularized_gradientAffineModel (f : E → ℝ) (xBar : E)
    {h : ℝ} (hh : 0 < h) :
    IsMinOn (quadraticallyRegularizedObjective (gradientAffineModel f xBar) (1 / h) xBar)
      Set.univ (gradient_method f (fun _ ↦ h) xBar 1) := by
  rw [isMinOn_univ_iff]
  intro x
  have hδ : (1 / h : ℝ) ≠ 0 := one_div_ne_zero hh.ne'
  have hrecip : (1 / h : ℝ)⁻¹ = h := by simp
  have hstep : gradient_method f (fun _ ↦ h) xBar 1 = xBar - h • ∇ f xBar := by
    simpa only [gradient_method_zero] using gradient_method_succ f (fun _ ↦ h) xBar 0
  rw [gradient_quadratic_model_eq_completedSquare f xBar
      (gradient_method f (fun _ ↦ h) xBar 1) hδ,
    gradient_quadratic_model_eq_completedSquare f xBar x hδ]
  simp only [hstep, hrecip, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, add_zero]
  have hnonneg : 0 ≤ ((1 / h : ℝ) / 2) * ‖x - (xBar - h • ∇ f xBar)‖ ^ (2 : ℕ) := by
    positivity
  linarith

end GradientDescent
