/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.StrongPositivity

/-!
# Hessian comparison with Assumption A2

A `C²` functional with strongly positive Hessian at `f` has Hessian satisfying
Assumption A2 at `f`. Twice continuous differentiability gives self-adjointness,
and strong positivity supplies the uniform quadratic lower bound.
-/

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/- vogel | Chap02.Theorem_2_43 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Theorem_2_43.Comparison -/
#check (_root_.ContDiffAt.hessian_selfAdjointStronglyPositive :
  ∀ (J : H → ℝ) (f : H) (hJ : ContDiffAt ℝ 2 J f)
    (hHess : (hessian J f).IsStronglyPositive),
    ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J f))
