/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import ReasLib.Analysis.InnerProductSpace.Positive

/-!
# Strong positivity of Hessians

Pointwise twice continuous differentiability and a uniform positive quadratic lower bound
give a self-adjoint strongly positive Hessian on a real Hilbert space.
-/

public section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `J` is `C²` at `f` and the quadratic form of its Hessian at `f` is uniformly bounded
below by a positive multiple of the squared norm, then that Hessian is self-adjoint and
strongly positive. -/
theorem ContDiffAt.hessian_selfAdjointStronglyPositive
    (J : H → ℝ) (f : H) (hJ : ContDiffAt ℝ 2 J f)
    (hHess : (hessian J f).IsStronglyPositive) :
    ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J f) :=
  ContinuousLinearMap.SelfAdjointStronglyPositive.ofSelfAdjoint_isStronglyPositive
    (hessian_isSelfAdjoint hJ) hHess
