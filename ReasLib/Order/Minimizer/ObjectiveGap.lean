module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr

public section

universe u

namespace IsMinOn

/-- If `xStar` globally minimizes `f`, the objective gap from `x hatK` to `xStar`
is at least the gap from `x hatK` to `x (N + 1)`. -/
theorem next_iterate_gap_le_gap_to_min
    {E : Type u} (f : E → ℝ) (x : ℕ → E) (xStar : E) (N hatK : ℕ)
    (hxStar : IsMinOn f Set.univ xStar) :
    f (x hatK) - f xStar ≥ f (x hatK) - f (x (N + 1)) := by
  have hxStar_le : f xStar ≤ f (x (N + 1)) := (isMinOn_univ_iff.mp hxStar) (x (N + 1))
  exact sub_le_sub_left hxStar_le (f (x hatK))

end IsMinOn
