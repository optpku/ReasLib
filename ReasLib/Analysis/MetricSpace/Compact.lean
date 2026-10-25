/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Sequences

@[expose] public section

/-- In a proper metric space, closedness and boundedness are equivalent to sequential
compactness. -/
theorem Metric.isClosed_bounded_iff_isSeqCompact {X : Type*} [MetricSpace X]
    [ProperSpace X] (s : Set X) :
    (IsClosed s ∧ Bornology.IsBounded s) ↔ IsSeqCompact s :=
  Metric.isCompact_iff_isClosed_bounded.symm.trans isCompact_iff_isSeqCompact

/-- A sequentially compact metric space is complete and bounded. -/
theorem SeqCompactSpace.complete_and_bounded (X : Type*) [MetricSpace X]
    (hX : SeqCompactSpace X) : CompleteSpace X ∧ BoundedSpace X := by
  have hc : CompactSpace X := compactSpace_iff_seqCompactSpace.mpr hX
  have hu : IsCompact (Set.univ : Set X) := hc.isCompact_univ
  exact ⟨@complete_of_compact X _ hc,
    Bornology.isBounded_univ.mp hu.isBounded⟩

/-- A sequentially compact set in a metric space is closed and bounded. -/
theorem IsSeqCompact.isClosed_and_isBounded {X : Type*} [MetricSpace X] {s : Set X}
    (hs : IsSeqCompact s) : IsClosed s ∧ Bornology.IsBounded s :=
  ⟨hs.isCompact.isClosed, hs.isCompact.isBounded⟩

end
