/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.Newton.LocalConvergence

/-!
# Newton's quadratic error estimate

This exercise records the bound on the Newton error at every step under the
hypotheses of local convergence.
-/

open scoped Gradient

namespace Newton

universe u

/- vogel | Chap03.Exercise_3_8 | ComputationalMethodsInverseProblems_Vogel_2002.Chap03.Exercise_3_8
Under the setup of Theorem 3.11, equation (3.19) bounds
`‖f (v + 1) - fStar‖` by `c_* * ‖f v - fStar‖ ^ 2`, where the source coefficient
`c_*` is `spectralConvergenceConstant J fStar γ`. The intermediate inequality
(3.20) is part of the derivation of this bound. -/
#check (_root_.Newton.iterate_quadratic_error_bound_of_stronglyPositiveHessian :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) (f : ℕ → H) (fStar : H) {γ : NNReal}
    (_hSecondDerivative :
      ∀ y ∈ Metric.ball fStar (1 / (2 * spectralConvergenceConstant J fStar γ)),
        HasFDerivAt J (fderiv ℝ J y) y ∧
          HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) y) y)
    (_hgrad : gradient J fStar = 0)
    (_hHess :
      ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J fStar))
    (_hLip : LipschitzWith γ (hessian J))
    (_hNewton : IsIterateSequence J f)
    (_h0 : ‖f 0 - fStar‖ < 1 / (2 * spectralConvergenceConstant J fStar γ))
    (v : ℕ),
    ‖f (v + 1) - fStar‖ ≤ spectralConvergenceConstant J fStar γ * ‖f v - fStar‖ ^ 2)

end Newton
