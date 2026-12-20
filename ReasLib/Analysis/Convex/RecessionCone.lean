/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Recession cone of a function

`Function.recessionCone` takes the zero sublevel set of a supplied real-valued
recession profile. If the profile is the recession function of a proper convex
function, the cone consists of the directions with nonpositive recession slope.
The definition accepts the profile as an argument and works on any domain.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 8.
-/

universe u

@[expose] public section

namespace Function

/-- Given a real-valued function `f` and a real-valued profile `f0_plus` on `α`,
the recession cone of `f` is the set of points `y` where `f0_plus y ≤ 0`. -/
def recessionCone {α : Type u} (f : α → Real) (f0_plus : α → Real) : Set α :=
  {y | f0_plus y ≤ 0}

end Function

