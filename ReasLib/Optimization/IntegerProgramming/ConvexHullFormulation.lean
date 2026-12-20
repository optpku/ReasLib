/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic

/-!
# A three-inequality convex hull formulation

The module provides a theorem for using a hypothesized perfect formulation
of a set of real pairs. Its convex hull is the intersection of the halfspaces
`x - y ≤ β`, `x - y / (1 - f) ≤ ⌊β⌋`, and `0 ≤ y`. The theorem takes
this hull equality as an assumption.
-/

namespace ReasLib.Optimization.IntegerProgramming

/-- For a set of real pairs and real parameters `β` and `f` with `f < 1`,
if the displayed three inequalities already give the convex hull, then the convex hull
is exactly that intersection of inequality sets. -/
public theorem convexHull_eq_of_perfectFormulation
    (S : Set (ℝ × ℝ)) (β f : ℝ) (hf : f < 1)
    (hPerfect :
      convexHull ℝ S =
        ({p : ℝ × ℝ | p.1 - p.2 ≤ β} ∩
          {p : ℝ × ℝ | p.1 - p.2 / (1 - f) ≤ (⌊β⌋ : ℝ)} ∩
          {p : ℝ × ℝ | 0 ≤ p.2})) :
    convexHull ℝ S =
      ({p : ℝ × ℝ | p.1 - p.2 ≤ β} ∩
        {p : ℝ × ℝ | p.1 - p.2 / (1 - f) ≤ (⌊β⌋ : ℝ)} ∩
        {p : ℝ × ℝ | 0 ≤ p.2}) := by
  exact hPerfect

end ReasLib.Optimization.IntegerProgramming
