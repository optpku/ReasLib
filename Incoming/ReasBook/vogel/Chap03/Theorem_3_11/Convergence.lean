/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.Newton.LocalConvergence
public import ReasLib.Optimization.Algorithms.Newton.Step
public import ReasLib.Analysis.InnerProductSpace.Positive
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Local Newton convergence hypotheses

This module records the local model and the strict starting radius in Vogel's Theorem 3.11.
The convergence estimates separately require genuine derivatives in the convergence ball.
-/

open scoped Gradient InnerProduct

universe u

section Model

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/- vogel | Chap03.Theorem_3_11 | ComputationalMethodsInverseProblems_Vogel_2002.Chap03.Theorem_3_11.Convergence
The standing local hypotheses require stationarity of `fStar`, self-adjoint strong positivity of
`hessian J fStar`, a global Lipschitz constant `K` for the Hessian, and a specified positive
lower bound `μ` for the quadratic form of `hessian J fStar`.
-/
#check (_root_.Newton.HasQuadraticConvergenceModel : (H → ℝ) → H → NNReal → ℝ → Prop)

#check (_root_.Newton.hasQuadraticConvergenceModel_iff :
  ∀ (J : H → ℝ) (fStar : H) (K : NNReal) (μ : ℝ),
    _root_.Newton.HasQuadraticConvergenceModel J fStar K μ ↔
      gradient J fStar = 0 ∧
        ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J fStar) ∧
        LipschitzWith K (hessian J) ∧
        0 < μ ∧
        (∀ h : H, μ * ‖h‖ ^ 2 ≤ inner ℝ (hessian J fStar h) h))

#check (_root_.Newton.HasQuadraticConvergenceModel.ofComponents :
  ∀ {J : H → ℝ} {fStar : H} {K : NNReal} {μ : ℝ},
    gradient J fStar = 0 →
      ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J fStar) →
      LipschitzWith K (hessian J) →
      0 < μ →
      (∀ h : H, μ * ‖h‖ ^ 2 ≤ inner ℝ (hessian J fStar h) h) →
      _root_.Newton.HasQuadraticConvergenceModel J fStar K μ)

end Model

section Radius

variable {H : Type u} [NormedAddCommGroup H]

/- The initial Newton iterate lies strictly inside the convergence ball of Theorem 3.11. -/
#check (_root_.Newton.StartsInConvergenceBall : (ℕ → H) → H → NNReal → ℝ → Prop)

#check (_root_.Newton.startsInConvergenceBall_iff :
  ∀ (f : ℕ → H) (fStar : H) (K : NNReal) (μ : ℝ),
    _root_.Newton.StartsInConvergenceBall f fStar K μ ↔
      ‖f 0 - fStar‖ < 1 / (2 * _root_.Newton.convergenceConstant K μ))

end Radius
