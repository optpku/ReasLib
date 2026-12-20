/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Topology.Compactness.Lindelof

/-!
# Local comparison of measures

Domination on measurable subsets of open neighborhoods implies global domination
on a second-countable space.
-/

public section

open MeasureTheory Set

/-- Local domination of Borel measures glues over a second-countable space. -/
lemma MeasureTheory.Measure.le_of_locally_le {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ ν : Measure X)
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ t, MeasurableSet t → t ⊆ U → μ t ≤ ν t) : μ ≤ ν := by
  classical
  cases isEmpty_or_nonempty X with
  | inl hi =>
    apply Measure.le_iff.mpr
    intro t _
    have hempty : t = ∅ := eq_empty_iff_forall_notMem.mpr (fun x _ ↦ hi.false x)
    simp [hempty]
  | inr hi =>
    choose U hU hxU hle using h
    obtain ⟨c, hc⟩ :=
      @IsLindelof.indexed_countable_subcover X _ univ X hi isLindelof_univ U hU
      (show (univ : Set X) ⊆ ⋃ x, U x from fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩)
    let V : ℕ → Set X := disjointed (fun n ↦ U (c n))
    have hV : ∀ n, MeasurableSet (V n) :=
      MeasurableSet.disjointed (fun n ↦ (hU (c n)).measurableSet)
    have hcover : ⋃ n, V n = univ := by
      rw [iUnion_disjointed]
      exact eq_univ_of_univ_subset hc
    apply Measure.le_iff.mpr
    intro t ht
    have htcover : t = ⋃ n, t ∩ V n := by rw [← inter_iUnion, hcover, inter_univ]
    calc
      μ t = ∑' n, μ (t ∩ V n) := by
        calc
          μ t = μ (⋃ n, t ∩ V n) := congrArg μ htcover
          _ = _ := measure_iUnion
            (pairwise_disjoint_mono (disjoint_disjointed _) (fun _ ↦ inter_subset_right))
            (fun n ↦ ht.inter (hV n))
      _ ≤ ∑' n, ν (t ∩ V n) := ENNReal.tsum_le_tsum (fun n ↦
        hle (c n) _ (ht.inter (hV n))
          (inter_subset_right.trans (disjointed_subset _ n)))
      _ = ν t := by
        calc
          _ = ν (⋃ n, t ∩ V n) := (measure_iUnion
            (pairwise_disjoint_mono (disjoint_disjointed _) (fun _ ↦ inter_subset_right))
            (fun n ↦ ht.inter (hV n))).symm
          _ = ν t := congrArg ν htcover.symm
