module

public import Mathlib.Data.NNReal.Defs
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

/-- An admissible constant parameter for the nonconvex proximal-gradient stepsize strategy is
a positive real value strictly greater than half the nonnegative smoothness bound. -/
abbrev ProximalGradientConstantStepsizeParameter (Lf : NNReal) :=
  { barL : Set.Ioi (0 : ℝ) // (Lf : ℝ) / 2 < (barL : ℝ) }

namespace ProximalGradientConstantStepsizeParameter

/-- An admissible constant parameter is strictly greater than half the smoothness bound. -/
theorem lower_bound {Lf : NNReal} (barL : ProximalGradientConstantStepsizeParameter Lf) :
    (Lf : ℝ) / 2 < (barL : ℝ) :=
  barL.2

end ProximalGradientConstantStepsizeParameter
