/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Optimality
public import ReasLib.Analysis.Normed.LocalMin

/-!
# Theorem 2.43

A stationary point with a strongly positive Hessian is a strict local minimizer
under second Fréchet differentiability, by a local quadratic growth bound.
Pointwise `C²` regularity also suffices for the strict local minimum criterion.
-/

open scoped Topology

variable {H : Type*} [NormedAddCommGroup H]

#check (_root_.ReasLib.isLocalMin_of_quadratic_lower_bound :
  ∀ (J : H → ℝ) (fStar : H) {c : ℝ}, 0 < c →
    (∀ᶠ x in 𝓝 fStar, J fStar + c * ‖x - fStar‖ ^ 2 ≤ J x) →
    IsLocalMin J fStar)

#check (_root_.ReasLib.eventually_lt_of_quadratic_lower_bound :
  ∀ (J : H → ℝ) (fStar : H) {c : ℝ}, 0 < c →
    (∀ᶠ x in 𝓝 fStar, J fStar + c * ‖x - fStar‖ ^ 2 ≤ J x) →
    ∀ᶠ x in 𝓝[≠] fStar, J fStar < J x)

variable [InnerProductSpace ℝ H] [CompleteSpace H]

#check (_root_.ReasLib.eventually_quadratic_lower_bound_of_hessian_stronglyPositive :
  ∀ (J : H → ℝ) (fStar : H),
    (∀ᶠ y in 𝓝 fStar, HasFDerivAt J (fderiv ℝ J y) y) →
    HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) fStar) fStar →
    gradient J fStar = 0 →
    (hessian J fStar).IsStronglyPositive →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 fStar, J fStar + c * ‖x - fStar‖ ^ 2 ≤ J x)

/- vogel | Chap02.Theorem_2_43 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Theorem_2_43 -/
#check (_root_.ReasLib.IsStrictLocalMin.of_hessian_stronglyPositive :
  ∀ (J : H → ℝ) (fStar : H),
    (∀ᶠ y in 𝓝 fStar, HasFDerivAt J (fderiv ℝ J y) y) →
    HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) fStar) fStar →
    gradient J fStar = 0 →
    (hessian J fStar).IsStronglyPositive →
    ReasLib.IsStrictLocalMin J fStar)

#check (_root_.ReasLib.IsStrictLocalMin.of_contDiffAt_of_hessian_stronglyPositive :
  ∀ (J : H → ℝ) (fStar : H), ContDiffAt ℝ 2 J fStar →
    gradient J fStar = 0 →
    (hessian J fStar).IsStronglyPositive →
    ReasLib.IsStrictLocalMin J fStar)
