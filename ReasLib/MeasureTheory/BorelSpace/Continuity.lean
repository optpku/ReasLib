/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import ReasLib.Topology.Cover.OpenClosed

import Mathlib.Data.Fintype.EquivFin
public import ReasLib.MeasureTheory.MeasurableSpace.CountableCover
import Mathlib.Topology.Compactness.Lindelof

/-!
# Borel measurability and continuity on covers

The discontinuity set of an arbitrary function between metric spaces is Borel.
In the other direction, continuity on each member of a countable measurable
cover suffices for Borel measurability. In particular, this applies to a finite
cover whose members are each open or closed.
-/

public section

universe u v

variable {Ω₁ : Type u} {Ω₂ : Type v}
  [MetricSpace Ω₁] [MeasurableSpace Ω₁] [BorelSpace Ω₁] [MetricSpace Ω₂]

/-- The set of discontinuity points of a function between metric spaces is Borel measurable
when the domain is equipped with its Borel σ-algebra. -/
theorem measurableSet_of_not_continuousAt (f : Ω₁ → Ω₂) :
    MeasurableSet {x : Ω₁ | ¬ ContinuousAt f x} := by
  exact (measurableSet_of_continuousAt f).compl

namespace MeasureTheory

open Set

/-- A function continuous on each piece of a countable measurable cover is measurable
when the domain has measurable opens and the codomain carries its Borel σ-algebra. -/
theorem measurable_of_continuousOn_countable_cover
    {α β ι : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [Countable ι]
    (f : α → β) (pieces : ι → Set α) (hpieces : ∀ i, MeasurableSet (pieces i))
    (hunion : (⋃ i, pieces i) = univ) (hf : ∀ i, ContinuousOn f (pieces i)) :
    Measurable f := by
  exact measurable_of_countable_cover f pieces hpieces hunion
    fun i ↦ (hf i).domRestrict.measurable

/-- On a Lindelöf space it suffices to test measurability on an arbitrary open cover. -/
theorem measurable_of_open_cover
    {α β ι : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [LindelofSpace α] [MeasurableSpace β] (f : α → β) (U : ι → Set α)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (hf : ∀ i, Measurable ((U i).domRestrict f)) :
    Measurable f := by
  obtain ⟨s, hs, h⟩ := isLindelof_univ.elim_countable_subcover U hU
    (fun x _ ↦ mem_iUnion.mpr (hcover x))
  let : Countable s := hs.to_subtype
  refine measurable_of_countable_cover f (fun i : s ↦ U i) (fun i ↦ (hU i).measurableSet)
    (iUnion_eq_univ_iff.mpr ?_) (fun i ↦ hf i)
  intro x
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (h (mem_univ x))
  exact ⟨⟨i, hi⟩, hx⟩

/-- A continuous function, or a function continuous on each piece of a finite open-or-closed
cover, is measurable from a space with measurable opens to a Borel space. -/
theorem measurable_of_continuous_or_continuousOnCover
    {α : Type u} {β : Type v} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    (f : α → β)
    (hf : Continuous f ∨ ∃ cover : FiniteOpenClosedCover α, ContinuousOnCover f cover) :
    Measurable f := by
  rcases hf with hcont | ⟨cover, hcover⟩
  · exact hcont.measurable
  · have hcountable : Countable cover.Index :=
      @Finite.to_countable _ (Fintype.finite cover.instFintypeIndex)
    have hpieces : ∀ i, MeasurableSet (cover.pieces i) := fun i ↦
      (cover.pieces_topology i).elim IsOpen.measurableSet IsClosed.measurableSet
    exact @measurable_of_continuousOn_countable_cover α β cover.Index _ _ _ _ _ _ hcountable
      f cover.pieces hpieces cover.iUnion_eq_univ hcover

end MeasureTheory
