module

public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration
public import ReasLib.Optimization.LineSearch.ExactStep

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

end GradientDescent
