/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.MetricSpace.PointwiseGrowth
public import ReasLib.Optimization.BestValue

/-!
# Best objective gap and pointwise growth

For a real-valued function on a metric space, the best objective value on a finite
prefix minus the value at a reference point is bounded by the pointwise growth
function at that reference point, evaluated at the smallest sampled distance to it.
The bound is in `WithTop ℝ` to allow unbounded growth on the corresponding ball.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 3.
-/

public section

universe u

/-- For a real-valued objective `f` on a metric space, the minimum of `f (xSeq i)` over
indices `0` through `k` minus `f xStar` is bounded by the pointwise growth function at
`xStar`, evaluated at the minimum distance from `xSeq i` to `xStar` over the same inclusive
prefix. The bound is in `WithTop ℝ`, so unbounded growth on the closed ball is represented
by `⊤`. -/
theorem best_value_gap_le_pointwiseGrowthFunction_at_best_dist
    {X : Type u} [MetricSpace X] (f : X → ℝ) (xSeq : ℕ → X) (xStar : X) (k : ℕ) :
    (↑((⨅ i : Fin (k + 1), f (xSeq i)) - f xStar) : WithTop ℝ) ≤
      pointwiseGrowthFunction f xStar (⨅ i : Fin (k + 1), dist (xSeq i) xStar) := by
  exact bestFunctionValueGapUpTo_le_modulusAtBestRadius
    f (pointwiseGrowthFunction f xStar) (pointwiseGrowthFunction_monotone f xStar)
    xSeq xStar (fun i ↦ dist (xSeq i) xStar) k
    (fun i ↦ sub_le_pointwiseGrowthFunction_dist f xStar (xSeq i))

end
