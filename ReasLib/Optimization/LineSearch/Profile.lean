/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Basic.Real.Basic

/-!
# The scalar line-search profile

Restricting an objective to the affine line through the base point in a
search direction gives a scalar function of the step parameter. At
parameter zero this profile recovers the objective value at the base point.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 3.
-/

public section

namespace LineSearch

universe u

variable {X : Type u} [AddCommMonoid X] [Module ℝ X]

/-- The one-dimensional line-search profile `τ ↦ J (f_v + τ • p_v)`. -/
@[expose]
def profile (J : X → ℝ) (f_v p_v : X) : ℝ → ℝ :=
  fun τ ↦ J (f_v + τ • p_v)

/-- Evaluating `LineSearch.profile` recovers `J (f_v + τ • p_v)`. -/
theorem profile_apply (J : X → ℝ) (f_v p_v : X) (τ : ℝ) :
    profile J f_v p_v τ = J (f_v + τ • p_v) := rfl

end LineSearch
