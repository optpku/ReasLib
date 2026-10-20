import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_12
import ReasLib.Analysis.InnerProductSpace.MetricProjection

universe u

/- Theorem 5.4 (1): the point projection onto a nonempty closed convex set in a complete real
inner product space, hence in particular in a Euclidean space, is firmly nonexpansive. -/
#check (_root_.metricProjection_firmly_nonexpansive :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
      (hC_convex : Convex ℝ C) (v w : E),
    inner ℝ
        (projectionPoint C hC_nonempty hC_closed hC_convex v -
          projectionPoint C hC_nonempty hC_closed hC_convex w) (v - w) ≥
      ‖projectionPoint C hC_nonempty hC_closed hC_convex v -
        projectionPoint C hC_nonempty hC_closed hC_convex w‖ ^ 2)

/- The distance between two point projections is at most the distance between the points. -/
#check (_root_.projectionPoint_norm_sub_le :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
      (hC_convex : Convex ℝ C) (x y : E),
    ‖projectionPoint C hC_nonempty hC_closed hC_convex x -
      projectionPoint C hC_nonempty hC_closed hC_convex y‖ ≤ ‖x - y‖)

/- Theorem 5.4 (2): the point projection onto a nonempty closed convex set in a complete real
inner product space, hence in particular in a Euclidean space, is nonexpansive in the canonical
`LipschitzWith 1` form. -/
#check (_root_.metricProjection_nonexpansive :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
      (hC_convex : Convex ℝ C),
    LipschitzWith 1 (projectionPoint C hC_nonempty hC_closed hC_convex))
