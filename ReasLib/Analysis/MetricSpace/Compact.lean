/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Sequences

/-!
# Compactness in metric spaces

In a proper metric space, a set is sequentially compact exactly when it
is closed and bounded. Sequential compactness implies completeness
and boundedness for a whole metric space. An open cover of a sequentially
compact set has a Lebesgue number, a uniform positive radius for which
each ball centered in the set lies in a cover member.

## References

* Terence Tao, *Analysis II* (2022), Chapter 1.
* Jiří Lebl, *Basic Analysis I: Introduction to Real Analysis, Volume I* (2025), Chapter 7.
-/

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

/-- A compact set in a Hausdorff pseudometric space is closed and bounded. -/
theorem IsCompact.isClosed_and_isBounded {X : Type*} [PseudoMetricSpace X]
    [T2Space X] {K : Set X} (hK : IsCompact K) :
    IsClosed K ∧ Bornology.IsBounded K :=
  ⟨hK.isClosed, hK.isBounded⟩

/-- Every open cover of a sequentially compact set in a pseudometric space admits
a positive radius such that each ball centered in the set lies in a cover member. -/
theorem IsSeqCompact.lebesgue_number_lemma {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hseq : IsSeqCompact K) {I : Type*} (U : I → Set X)
    (hUopen : ∀ i, IsOpen (U i)) (hcover : K ⊆ ⋃ i, U i) :
    ∃ δ > 0, ∀ x ∈ K, ∃ i : I, Metric.ball x δ ⊆ U i :=
  lebesgue_number_lemma_of_metric hseq.isCompact hUopen hcover

end
