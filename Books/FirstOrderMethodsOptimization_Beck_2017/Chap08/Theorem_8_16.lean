module

public import ReasLib.Analysis.MetricSpace.Fejer

@[expose] public section

universe u

section

variable {α : Type u} [PseudoMetricSpace α]

/- dist_antitone_of_fejer_point: the canonical Fejér characterization supplies the antitone
distance profile for every point of the reference set. -/
#check (isFejerMonotoneWithRespectTo_iff_antitone_dist :
  ∀ (x : ℕ → α) (S : Set α),
    IsFejerMonotoneWithRespectTo x S ↔ ∀ y ∈ S, Antitone (fun k ↦ dist (x k) y))

/- subseq_dist_tendsto_zero_of_mapClusterPt: a sequential cluster point yields a strictly
increasing subsequence whose distances to that point converge to zero. -/
#check (subseq_dist_tendsto_zero_of_mapClusterPt :
  ∀ {x : ℕ → α} {y : α}, MapClusterPt y Filter.atTop x →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Filter.Tendsto (fun n ↦ dist (x (ψ n)) y) Filter.atTop (nhds 0))

/- tendsto_of_antitone_dist_subseq_tendsto_zero: an antitone distance profile with a
subsequence converging to zero implies convergence of the whole sequence. -/
#check (tendsto_of_antitone_dist_subseq_tendsto_zero :
  ∀ {x : ℕ → α} {y : α}, Antitone (fun k ↦ dist (x k) y) →
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Filter.Tendsto (fun n ↦ dist (x (ψ n)) y) Filter.atTop (nhds 0)) →
    Filter.Tendsto x Filter.atTop (nhds y))

/- Theorem 8.16: if a sequence is Fejér monotone with respect to a set, all its sequential
cluster points belong to that set, and at least one sequential cluster point exists, then the
whole sequence converges to one of its sequential cluster points. -/
#check (tendsto_to_limitPoint_of_isFejerMonotoneWithRespectTo :
  ∀ {x : ℕ → α} {S : Set α},
    (∀ y ∈ S, ∀ k : ℕ, dist (x (k + 1)) y ≤ dist (x k) y) →
    ({y : α | MapClusterPt y Filter.atTop x} ⊆ S) →
    (∃ y : α, MapClusterPt y Filter.atTop x) →
    ∃ y : α, MapClusterPt y Filter.atTop x ∧ Filter.Tendsto x Filter.atTop (nhds y))

end

end
