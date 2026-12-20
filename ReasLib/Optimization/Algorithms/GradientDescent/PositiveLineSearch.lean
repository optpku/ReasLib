/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration
public import ReasLib.Optimization.LineSearch.ExactStep

/-!
# Exact gradient line search with positive steps

The positive exact line-search predicate applies the exact schedule
condition to the gradient descent trajectory from a given initial point.
It is equivalent to requiring at each iterate that the chosen step is
positive and minimizes the objective along the open negative-gradient ray.
-/

public section

namespace GradientDescent

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A step-size sequence `τ` is an exact line search for the steepest-descent
iterates of `J` from `f0` when, at each iteration `v`, the value `τ v`
is positive and minimizes the line-search profile over `Set.Ioi (0 : ℝ)`
in the negative-gradient direction. -/
@[expose] def IsPositiveExactLineSearch (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H) : Prop :=
  LineSearch.IsExactSchedule J (gradient_method J τ f0)
    (fun v ↦ direction J (gradient_method J τ f0 v)) τ

/-- Characterization of exact line search as the pointwise minimizer condition
on the positive line-search ray. -/
theorem isPositiveExactLineSearch_iff (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H) :
    IsPositiveExactLineSearch J τ f0 ↔
      ∀ v, LineSearch.IsExactStep J (gradient_method J τ f0 v)
        (direction J (gradient_method J τ f0 v)) (τ v) :=
  Iff.rfl

/-- Evaluating the line-search profile in the negative-gradient direction
gives the objective at the gradient-descent update with the same step size. -/
theorem profile_apply_eq_update (J : H → ℝ) (f : H) (τ : ℝ) :
    LineSearch.profile J f (direction J f) τ = J (update J τ f) := by
  rw [LineSearch.profile_apply, update_apply]

end GradientDescent
