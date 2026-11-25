module

public import ReasLib.Analysis.MetricSpace.PointwiseGrowth
public import ReasLib.Optimization.BestValue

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
