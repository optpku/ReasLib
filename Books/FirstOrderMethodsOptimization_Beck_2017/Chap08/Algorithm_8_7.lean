module

public import ReasLib.Analysis.InnerProductSpace.MetricProjection

@[expose] public section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Algorithm 8.7: for two nonempty closed convex sets, the alternating-projection sequence
starts in the second set and repeatedly projects onto the first set and then the second set. -/
#check (_root_.alternating_projection_method :
  (S₁ S₂ : Set E) →
    (hS₁_nonempty : S₁.Nonempty) → (hS₁_closed : IsClosed S₁) → (hS₁_convex : Convex ℝ S₁) →
    (hS₂_nonempty : S₂.Nonempty) → (hS₂_closed : IsClosed S₂) → (hS₂_convex : Convex ℝ S₂) →
    (x0 : S₂) → ℕ → S₂)

/- The alternating-projection sequence starts at the prescribed initial point in `S₂`. -/
#check (_root_.alternating_projection_method_zero :
  ∀ (S₁ S₂ : Set E)
    (hS₁_nonempty : S₁.Nonempty) (hS₁_closed : IsClosed S₁) (hS₁_convex : Convex ℝ S₁)
    (hS₂_nonempty : S₂.Nonempty) (hS₂_closed : IsClosed S₂) (hS₂_convex : Convex ℝ S₂)
    (x0 : S₂),
    alternating_projection_method S₁ S₂ hS₁_nonempty hS₁_closed hS₁_convex
      hS₂_nonempty hS₂_closed hS₂_convex x0 0 = x0)

/- One step applies the metric projection onto `S₁` followed by the metric projection onto `S₂`. -/
#check (_root_.alternating_projection_method_succ :
  ∀ (S₁ S₂ : Set E)
    (hS₁_nonempty : S₁.Nonempty) (hS₁_closed : IsClosed S₁) (hS₁_convex : Convex ℝ S₁)
    (hS₂_nonempty : S₂.Nonempty) (hS₂_closed : IsClosed S₂) (hS₂_convex : Convex ℝ S₂)
    (x0 : S₂) (k : ℕ),
    alternating_projection_method S₁ S₂ hS₁_nonempty hS₁_closed hS₁_convex
      hS₂_nonempty hS₂_closed hS₂_convex x0 (k + 1) =
      metricProjection S₂ hS₂_nonempty hS₂_closed hS₂_convex
        (metricProjection S₁ hS₁_nonempty hS₁_closed hS₁_convex
          (alternating_projection_method S₁ S₂ hS₁_nonempty hS₁_closed hS₁_convex
            hS₂_nonempty hS₂_closed hS₂_convex x0 k : E)))
