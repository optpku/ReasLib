module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic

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
