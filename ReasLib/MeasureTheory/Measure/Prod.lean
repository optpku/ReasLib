/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Almost-everywhere measurability and graphs in products

Over a countable first coordinate space with measurable singletons,
almost-everywhere measurable sections assemble into an almost-everywhere
measurable function for the product measure.

For two s-finite measures, a measurable graph over the second coordinate
has product measure zero if the first measure vanishes on singletons.
Each fiber of the graph then has zero first-coordinate measure.
-/

public section

namespace MeasureTheory

/-- Almost-everywhere measurable sections indexed by a countable measurable space with
measurable singletons assemble into an almost-everywhere measurable function for the
product measure. -/
theorem aemeasurable_from_prod_countable_right
    {ι Ω E : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Ω] [MeasurableSpace E] (μ : Measure ι) (ℙ : Measure Ω)
    (g : ι → Ω → E) (hg : ∀ k, AEMeasurable (g k) ℙ) :
    AEMeasurable (fun output : ι × Ω ↦ g output.1 output.2) (μ.prod ℙ) := by
  let g' : ι → Ω → E := fun k ↦ (hg k).mk (g k)
  have hg'Measurable (k : ι) : Measurable (g' k) :=
    (hg k).measurable_mk
  have hglobalMeasurable :
      Measurable (fun output : ι × Ω ↦ g' output.1 output.2) :=
    measurable_from_prod_countable_right hg'Measurable
  have hsections : ∀ᵐ ω ∂ℙ, ∀ k, g' k ω = g k ω := by
    apply ae_all_iff.mpr
    intro k
    exact (hg k).ae_eq_mk.symm
  have hlifted :
      ∀ᵐ output ∂μ.prod ℙ, ∀ k, g' k output.2 = g k output.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ℙ)).ae hsections
  have hglobalAE :
      (fun output : ι × Ω ↦ g' output.1 output.2) =ᵐ[μ.prod ℙ]
        fun output ↦ g output.1 output.2 := by
    filter_upwards [hlifted] with output houtput
    exact houtput output.1
  exact hglobalMeasurable.aemeasurable.congr hglobalAE

namespace Measure

open scoped ENNReal

/-- A product measure with an atomless first marginal assigns measure
zero to any measurable graph over the second coordinate. -/
lemma prod_graph_eq_zero_of_nullSingleton_fst
    {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    {β : Type*} [MeasurableSpace β] {μ : Measure α} [SFinite μ] [NullSingletonClass μ]
    {ν : Measure β} [SFinite ν]
    {g : β → α} (hg : Measurable g) :
    (μ.prod ν) {p : α × β | p.1 = g p.2} = 0 := by
  have hgraph :
      MeasurableSet {p : α × β | p.1 = g p.2} := by
    simpa using measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
  -- Proof comment: integrate the singleton fiber masses over the second coordinate; every fiber is
  -- a singleton in the atomless first marginal.
  rw [Measure.prod_apply_symm hgraph]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  refine Filter.Eventually.of_forall fun b ↦ ?_
  simp [NullSingletonClass.measure_singleton]

end Measure

end MeasureTheory
