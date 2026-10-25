module

public import ReasLib.Analysis.InnerProductSpace.MetricProjection

universe u

/- Proposition 3.21: The metric projection onto a nonempty closed convex subset of a complete
real inner product space is constant on the outward ray from the projection through the point. -/
#check (metricProjection_add_smul_sub_metricProjection_eq :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (x : E) (lam : ℝ) (hlam : 0 ≤ lam),
    projectionPoint C hC_nonempty hC_closed hC_convex
        (projectionPoint C hC_nonempty hC_closed hC_convex x +
          lam • (x - projectionPoint C hC_nonempty hC_closed hC_convex x)) =
      projectionPoint C hC_nonempty hC_closed hC_convex x)
