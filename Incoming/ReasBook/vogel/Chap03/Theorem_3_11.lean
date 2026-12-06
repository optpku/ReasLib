/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.Newton.LocalConvergence

/-!
# Local quadratic convergence of Newton iteration

The source estimate uses the Hessian's Rayleigh infimum at the stationary point to
determine both the starting radius and the quadratic error coefficient.
-/

public section

noncomputable section

namespace Newton

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

#check (_root_.Newton.iterate_quadratic_error_bound :
    ∀ (J : H → ℝ) (f : ℕ → H) (fStar : H) {K : NNReal} {μ : ℝ}
    (hSecondDerivative :
      ∀ y ∈ Metric.ball fStar (1 / (2 * convergenceConstant K μ)),
        HasFDerivAt J (fderiv ℝ J y) y ∧
          HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) y) y)
    (hModel : HasQuadraticConvergenceModel J fStar K μ)
    (hNewton : IsIterateSequence J f)
    (h0 : StartsInConvergenceBall f fStar K μ),
    ∀ v : ℕ,
      ‖f (v + 1) - fStar‖ ≤
        convergenceConstant K μ * ‖f v - fStar‖ ^ 2)

#check (_root_.Newton.tendsto_of_quadratic_model :
    ∀ (J : H → ℝ) (f : ℕ → H) (fStar : H) {K : NNReal} {μ : ℝ}
    (hSecondDerivative :
      ∀ y ∈ Metric.ball fStar (1 / (2 * convergenceConstant K μ)),
        HasFDerivAt J (fderiv ℝ J y) y ∧
          HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) y) y)
    (hModel : HasQuadraticConvergenceModel J fStar K μ)
    (hNewton : IsIterateSequence J f)
    (h0 : StartsInConvergenceBall f fStar K μ),
    Filter.Tendsto f Filter.atTop (nhds fStar))

#check (_root_.Newton.hessianRayleighInf :
    (H → ℝ) → H → ℝ)

#check (_root_.Newton.spectralConvergenceConstant :
    (H → ℝ) → H → NNReal → ℝ)

#check (_root_.Newton.hessianRayleighInf_pos :
    ∀ [Nontrivial H]
    (J : H → ℝ) (fStar : H)
    (hHess :
      ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J fStar)),
    0 < hessianRayleighInf J fStar)

#check (_root_.Newton.hessianRayleighInf_mul_norm_sq_le_inner :
    ∀ [Nontrivial H]
    (J : H → ℝ) (fStar : H)
    (hHess :
      ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J fStar))
    (h : H),
    hessianRayleighInf J fStar * ‖h‖ ^ 2 ≤ inner ℝ (hessian J fStar h) h)

#check (_root_.Newton.HasQuadraticConvergenceModel.ofStronglyPositiveHessian :
    ∀ [Nontrivial H]
    (J : H → ℝ) (fStar : H) {γ : NNReal}
    (hgrad : gradient J fStar = 0)
    (hHess :
      ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J fStar))
    (hLip : LipschitzWith γ (hessian J)),
    HasQuadraticConvergenceModel J fStar γ (hessianRayleighInf J fStar))

/- vogel | Chap03.Theorem_3_11 | ComputationalMethodsInverseProblems_Vogel_2002.Chap03.Theorem_3_11
thm_3_11. Theorem 3.11. The coefficient `c_*` in (3.19) is the Hessian Lipschitz
constant divided by `lambda_min (H_*)`, represented by the Rayleigh infimum of the
Hessian at the stationary point. Self-adjoint strong positivity supplies the
positive quadratic-form lower bound.
-/
#check (_root_.Newton.tendsto_and_quadratic_error_bound :
    ∀ (J : H → ℝ) (f : ℕ → H) (fStar : H) {γ : NNReal}
    (hSecondDerivative :
      ∀ y ∈ Metric.ball fStar (1 / (2 * spectralConvergenceConstant J fStar γ)),
        HasFDerivAt J (fderiv ℝ J y) y ∧
          HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) y) y)
    (hgrad : gradient J fStar = 0)
    (hHess :
      ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J fStar))
    (hLip : LipschitzWith γ (hessian J))
    (hNewton : IsIterateSequence J f)
    (h0 : ‖f 0 - fStar‖ < 1 / (2 * spectralConvergenceConstant J fStar γ)),
    Filter.Tendsto f Filter.atTop (nhds fStar) ∧
      ∀ v : ℕ,
        ‖f (v + 1) - fStar‖ ≤ spectralConvergenceConstant J fStar γ * ‖f v - fStar‖ ^ 2)

/-- The coefficient `c_* = γ / lambda_min (H_*)` in Theorem 3.11, where the
denominator is the Rayleigh infimum of the Hessian at `fStar`. -/
def cStar (J : H → ℝ) (fStar : H) (γ : NNReal) : ℝ :=
  (γ : ℝ) / hessianRayleighInf J fStar

/-- Theorem 3.11. For a stationary point with self-adjoint strongly positive Hessian,
a global Hessian Lipschitz bound and genuine second derivatives throughout the
convergence ball, a Newton sequence starting strictly within the ball converges
and satisfies the quadratic estimate (3.19) with coefficient `cStar J fStar γ`. -/
theorem newtonConvergesWithQuadraticEstimate
    (J : H → ℝ) (f : ℕ → H) (fStar : H) {γ : NNReal}
    (hSecondDerivative :
      ∀ y ∈ Metric.ball fStar (1 / (2 * cStar J fStar γ)),
        HasFDerivAt J (fderiv ℝ J y) y ∧
          HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) y) y)
    (hgrad : gradient J fStar = 0)
    (hHess :
      ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J fStar))
    (hLip : LipschitzWith γ (hessian J))
    (hNewton : IsIterateSequence J f)
    (h0 : ‖f 0 - fStar‖ < 1 / (2 * cStar J fStar γ)) :
    Filter.Tendsto f Filter.atTop (nhds fStar) ∧
      ∀ v : ℕ,
        ‖f (v + 1) - fStar‖ ≤ cStar J fStar γ * ‖f v - fStar‖ ^ 2 := by
  exact tendsto_and_quadratic_error_bound J f fStar hSecondDerivative hgrad hHess hLip hNewton h0

end Newton
