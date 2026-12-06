/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.Newton.LocalConvergence

/-!
# Error bounds for Newton iteration

This module records the quadratic and halving error bounds for Newton sequences starting in
the open convergence ball.
-/

public section

noncomputable section

namespace Newton

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/- vogel | Chap03.Theorem_3_11 | ComputationalMethodsInverseProblems_Vogel_2002.Chap03.Theorem_3_11.ErrorBounds
Genuine second derivatives throughout the convergence ball give a quadratic error estimate
and a uniform halving bound, which keeps all Newton iterates in the ball.
-/
#check (_root_.Newton.iterate_quadratic_and_half_error_bounds :
    ∀ (J : H → ℝ) (f : ℕ → H) (fStar : H) {K : NNReal} {μ : ℝ},
    (∀ y ∈ Metric.ball fStar (1 / (2 * convergenceConstant K μ)),
      HasFDerivAt J (fderiv ℝ J y) y ∧
        HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) y) y) →
    HasQuadraticConvergenceModel J fStar K μ →
    IsIterateSequence J f →
    StartsInConvergenceBall f fStar K μ →
    (∀ v : ℕ, ‖f (v + 1) - fStar‖ ≤ convergenceConstant K μ * ‖f v - fStar‖ ^ 2) ∧
      (∀ v : ℕ, ‖f (v + 1) - fStar‖ ≤ ‖f v - fStar‖ / 2))

/-- The Newton errors satisfy the quadratic and halving estimates when the sequence starts
inside the convergence ball and the objective has genuine second derivatives there. -/
theorem quadraticErrorBound_and_halfErrorBound
    (J : H → ℝ) (f : ℕ → H) (fStar : H) {K : NNReal} {μ : ℝ}
    (hSecondDerivative : ∀ y ∈ Metric.ball fStar (1 / (2 * convergenceConstant K μ)),
      HasFDerivAt J (fderiv ℝ J y) y ∧
        HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) y) y)
    (hModel : HasQuadraticConvergenceModel J fStar K μ)
    (hNewton : IsIterateSequence J f)
    (h0 : StartsInConvergenceBall f fStar K μ) :
    (∀ v : ℕ, ‖f (v + 1) - fStar‖ ≤ convergenceConstant K μ * ‖f v - fStar‖ ^ 2) ∧
      (∀ v : ℕ, ‖f (v + 1) - fStar‖ ≤ ‖f v - fStar‖ / 2) :=
  iterate_quadratic_and_half_error_bounds J f fStar hSecondDerivative hModel hNewton h0

end Newton
