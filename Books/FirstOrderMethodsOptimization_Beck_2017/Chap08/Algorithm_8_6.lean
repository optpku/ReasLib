module

public import ReasLib.Optimization.Algorithms.Feasibility.GreedyProjection

universe u

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {m : ℕ}

/- Algorithm 8.6: projection iterates for an explicit selection rule, with the
farthest-set condition specified separately by admissibility. -/
#check (greedy_projection_method :
    ∀ (S : Fin m → Set E)
    (hS_nonempty : ∀ j, (S j).Nonempty) (hS_closed : ∀ j, IsClosed (S j))
    (hS_convex : ∀ j, Convex ℝ (S j)) (i : ℕ → E → Fin m) (x0 : E),
    ℕ → E)

#check (greedy_projection_method_is_admissible :
    ∀ (S : Fin m → Set E)
    (hS_nonempty : ∀ j, (S j).Nonempty) (hS_closed : ∀ j, IsClosed (S j))
    (hS_convex : ∀ j, Convex ℝ (S j)) (i : ℕ → E → Fin m) (x0 : E),
    Prop)

#check (greedy_projection_method_zero :
    ∀ (S : Fin m → Set E)
    (hS_nonempty : ∀ j, (S j).Nonempty) (hS_closed : ∀ j, IsClosed (S j))
    (hS_convex : ∀ j, Convex ℝ (S j)) (i : ℕ → E → Fin m) (x0 : E),
    greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 0 = x0)

#check (greedy_projection_method_succ :
    ∀ (S : Fin m → Set E)
    (hS_nonempty : ∀ j, (S j).Nonempty) (hS_closed : ∀ j, IsClosed (S j))
    (hS_convex : ∀ j, Convex ℝ (S j)) (i : ℕ → E → Fin m) (x0 : E) (k : ℕ),
    greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 (k + 1) =
      metricProjection
        (S (i k (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k)))
        (hS_nonempty (i k (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k)))
        (hS_closed (i k (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k)))
        (hS_convex (i k (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k)))
        (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k))

#check (greedy_projection_method_selected_set_farthest :
    ∀ {S : Fin m → Set E} {hS_nonempty : ∀ j, (S j).Nonempty}
    {hS_closed : ∀ j, IsClosed (S j)} {hS_convex : ∀ j, Convex ℝ (S j)}
    {i : ℕ → E → Fin m} {x0 : E}
    (h : greedy_projection_method_is_admissible S hS_nonempty hS_closed hS_convex i x0)
    (k : ℕ) (j : Fin m),
    infDist (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k) (S j) ≤
      infDist (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k)
        (S (i k (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k))))

end
