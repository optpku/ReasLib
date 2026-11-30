module

public import Mathlib.Basic.Real.Basic

universe u

@[expose] public section

namespace Function

/-- Given a real-valued function `f` and a real-valued profile `f0_plus` on `α`,
the recession cone of `f` is the set of points `y` where `f0_plus y ≤ 0`. -/
def recessionCone {α : Type u} (f : α → Real) (f0_plus : α → Real) : Set α :=
  {y | f0_plus y ≤ 0}

end Function

