/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.Newton.QuadraticModel
public import ReasLib.Analysis.Calculus.Gradient.Hessian

/-!
# Second-order Taylor models under a change of coordinates

Gradients transform by the adjoint and Hessians by congruence. The value
of the scalar second-order Taylor model is independent of the coordinates.
-/

public section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Taylor approximation commutes with an invertible linear change of variables. -/
theorem ContinuousLinearEquiv.comp_right_secondOrderTaylorModelAt
    (e : E ≃L[ℝ] F) {f : F → ℝ} (hf : ContDiff ℝ 2 f) (x y : E) :
    secondOrderTaylorModelAt (f ∘ e) x y = secondOrderTaylorModelAt f (e x) (e y) := by
  rw [secondOrderTaylorModelAt_apply, secondOrderTaylorModelAt_apply,
    e.comp_right_gradient, e.comp_right_hessian _ _ hf.contDiffAt.differentiableAt_gradient_of_two,
    ContinuousLinearMap.pullback_def]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe, map_sub]
