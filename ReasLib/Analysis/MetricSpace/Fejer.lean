/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Analysis.MetricSpace.Sequence

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

universe u

section

variable {α : Type u} [PseudoMetricSpace α]

/-- A sequence `x` is Fejér monotone with respect to `S` if, for every `y ∈ S`, the distance
from `x (k + 1)` to `y` is at most the distance from `x k` to `y` for every natural index `k`. -/
def IsFejerMonotoneWithRespectTo (x : ℕ → α) (S : Set α) : Prop :=
  ∀ y ∈ S, ∀ k : ℕ, dist (x (k + 1)) y ≤ dist (x k) y

/-- The Fejér monotonicity condition is equivalent to saying that, for each `y ∈ S`, the distance
profile `k ↦ dist (x k) y` is antitone. -/
theorem isFejerMonotoneWithRespectTo_iff_antitone_dist
    (x : ℕ → α) (S : Set α) :
    IsFejerMonotoneWithRespectTo x S ↔
      ∀ y ∈ S, Antitone (fun k ↦ dist (x k) y) := by
  constructor
  · intro hFejer y hyS
    -- For a fixed point `y ∈ S`, the one-step inequality makes the distance profile
    -- nonincreasing along successors, so mathlib upgrades it to an antitone sequence on `ℕ`.
    refine antitone_nat_of_succ_le ?_
    intro k
    exact hFejer y hyS k
  · intro hAntitone y hyS k
    -- Evaluating antitonicity at the successor relation recovers the displayed Fejér inequality.
    exact hAntitone y hyS (Nat.le_succ k)

/-- A Fejér-monotone sequence with at least one sequential cluster point converges to one
of its sequential cluster points if all its sequential cluster points belong to the reference
set. -/
theorem tendsto_to_limitPoint_of_isFejerMonotoneWithRespectTo
    {x : ℕ → α} {S : Set α}
    (hFejer : ∀ y ∈ S, ∀ k : ℕ, dist (x (k + 1)) y ≤ dist (x k) y)
    (hlimitPoints_subset : {y : α | MapClusterPt y Filter.atTop x} ⊆ S)
    (hlimitPoint : ∃ y : α, MapClusterPt y Filter.atTop x) :
    ∃ y : α, MapClusterPt y Filter.atTop x ∧ Filter.Tendsto x Filter.atTop (nhds y) := by
  obtain ⟨y, hyCluster⟩ := hlimitPoint
  have hyS : y ∈ S := hlimitPoints_subset hyCluster
  -- Since the chosen cluster point `y` belongs to `S`, Fejér monotonicity makes the
  -- distance profile to `y` nonincreasing along the entire sequence.
  have hAnti : Antitone (fun k ↦ dist (x k) y) :=
    (isFejerMonotoneWithRespectTo_iff_antitone_dist x S).mp hFejer y hyS
  have hSubseq : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Filter.Tendsto (fun n ↦ dist (x (ψ n)) y) Filter.atTop (nhds 0) :=
    subseq_dist_tendsto_zero_of_mapClusterPt hyCluster
  -- The chosen cluster point is reached by a subsequence, and antitonicity upgrades that
  -- subsequential distance limit to full convergence of the original sequence.
  refine ⟨y, hyCluster, ?_⟩
  exact tendsto_of_antitone_dist_subseq_tendsto_zero hAnti hSubseq

end
