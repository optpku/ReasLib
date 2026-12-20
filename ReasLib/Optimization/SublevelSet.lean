/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic

/-!
# The initial sublevel set

A starting point `x0` determines a sublevel set at height `f x0`. Its
members are exactly the points whose objective value is at most that of
the starting point.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 2.
-/

@[expose] public section

universe u

variable {E : Type u}

/-- The initial sublevel set `{y | f y ≤ f x0}` attached to the starting point `x0`. -/
abbrev initialSublevelSet (f : E → ℝ) (x0 : E) : Set E :=
  {y | f y ≤ f x0}

/-- Membership in `initialSublevelSet f x0` is exactly the inequality `f y ≤ f x0`. -/
theorem mem_initialSublevelSet {f : E → ℝ} {x0 y : E} :
    y ∈ initialSublevelSet f x0 ↔ f y ≤ f x0 :=
  Iff.rfl
