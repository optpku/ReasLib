module

public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.Convex.GradientModel
public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration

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
