module

public import ReasLib.Analysis.MetricSpace.DistanceToSets

universe u v

variable {α : Type u} [PseudoMetricSpace α] {ι : Type v}

#check (max_distance_to_sets : (ι → Set α) → α → ℝ)

#check (max_distance_to_sets_eq_iSup : ∀ (S : ι → Set α) (x : α),
  max_distance_to_sets S x = ⨆ i, Metric.infDist x (S i))

section

variable [Nonempty ι]

#check (@max_distance_to_sets_eq_sup'_univ α _ ι _ :
  ∀ (S : ι → Set α) [Fintype ι] (x : α),
  max_distance_to_sets S x =
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.infDist x (S i)))

end

section

variable [Finite ι] [Nonempty ι]

#check (max_distance_to_sets_le_add_dist : ∀ (S : ι → Set α) (x y : α),
  max_distance_to_sets S x ≤ max_distance_to_sets S y + dist x y)

/- Lemma 8.20: the maximum of a finite nonempty family of distance-to-set functions is
 globally Lipschitz continuous with constant one. -/
#check (lipschitzWith_max_distance_to_sets : ∀ (S : ι → Set α),
  LipschitzWith 1 (max_distance_to_sets S))

end
