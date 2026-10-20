module

public import ReasLib.Analysis.MetricSpace.MaxDistance

universe u v

section

variable {ι : Type v} {α : Type u} [Fintype ι] [Nonempty ι] [PseudoMetricSpace α]

#check (convex_feasibility_max_distance : (ι → Set α) → α → ℝ)

/- Definition 8.13: evaluating the maximum-distance objective gives the finite maximum of the
distances from the point to the sets in the family. -/
#check (convex_feasibility_max_distance_apply :
  ∀ (S : ι → Set α) (x : α), convex_feasibility_max_distance S x =
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.infDist x (S i)))

#check (set_nonempty_of_nonempty_iInter :
  ∀ {ι : Type v} {α : Type u} {S : ι → Set α},
    (⋂ i, S i).Nonempty → ∀ i, (S i).Nonempty)

#check (convex_feasibility_max_distance_nonneg :
  ∀ (S : ι → Set α) (x : α), 0 ≤ convex_feasibility_max_distance S x)

#check (convex_feasibility_max_distance_eq_zero_of_mem_iInter :
  ∀ (S : ι → Set α) {x : α}, x ∈ ⋂ i, S i →
    convex_feasibility_max_distance S x = 0)

#check (mem_iInter_of_convex_feasibility_max_distance_eq_zero :
  ∀ {S : ι → Set α}, (∀ i, IsClosed (S i)) → (⋂ i, S i).Nonempty →
    ∀ {x : α}, convex_feasibility_max_distance S x = 0 → x ∈ ⋂ i, S i)

#check (isMinOn_convex_feasibility_max_distance_iff_mem_iInter :
  ∀ {S : ι → Set α}, (∀ i, IsClosed (S i)) → (⋂ i, S i).Nonempty →
    ∀ {x : α}, IsMinOn (convex_feasibility_max_distance S) Set.univ x ↔ x ∈ ⋂ i, S i)

end
