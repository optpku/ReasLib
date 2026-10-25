/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpace

namespace MeasureTheory.Measure

/-- If a measure is not complete, then there exists a measure-zero set that is not measurable. -/
public lemma exists_zeroMeasure_notMeasurableSet_of_not_isComplete
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (hIncomplete : ¬ μ.IsComplete) :
    ∃ E : Set α, μ E = 0 ∧ ¬ MeasurableSet E := by
  rw [MeasureTheory.Measure.isComplete_iff] at hIncomplete
  push_neg at hIncomplete
  rcases hIncomplete with ⟨E, hE_zero, hE_not_meas⟩
  exact ⟨E, hE_zero, hE_not_meas⟩

/-- Any measure-zero set is Carathéodory measurable for the outer measure induced by the same
measure. -/
public lemma isCaratheodory_of_measure_eq_zero
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) {E : Set α}
    (hE_zero : μ E = 0) :
    μ.toOuterMeasure.IsCaratheodory E := by
  intro T
  simpa [MeasureTheory.Measure.toOuterMeasure_apply] using
    (MeasureTheory.measure_inter_add_diff₀ (μ := μ) T
      (MeasureTheory.NullMeasurableSet.of_null hE_zero)).symm

/-- A subset of a measure-zero set is Carathéodory measurable for the induced outer measure
and has measure zero. -/
public theorem isCaratheodory_and_measure_eq_zero_of_subset
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (A B : Set α) (hAB : A ⊆ B) (hBzero : μ B = 0) :
    μ.toOuterMeasure.IsCaratheodory A ∧ μ A = 0 := by
  have hAzero : μ A = 0 := MeasureTheory.measure_mono_null hAB hBzero
  exact ⟨isCaratheodory_of_measure_eq_zero μ hAzero, hAzero⟩

end MeasureTheory.Measure

namespace MeasureTheory

/-- A set that is not almost-everywhere equal to any measurable set is not null measurable. -/
public lemma not_nullMeasurableSet_of_not_ae_eq_measurableSet
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) {E : Set α}
    (hNotAEEq :
      ∀ t : Set α, MeasurableSet t →
        ¬ (E =ᵐ[μ] t)) :
    ¬ MeasureTheory.NullMeasurableSet E μ := by
  intro hE_nullMeasurable
  rcases hE_nullMeasurable.exists_measurable_superset_ae_eq with ⟨t, _, ht_meas, ht_ae_eq⟩
  exact hNotAEEq t ht_meas ht_ae_eq.symm

/-- If a set has no measurable almost-everywhere representative, then a set that is not null
measurable exists. -/
public lemma exists_not_nullMeasurableSet_of_exists_not_ae_eq_measurableSet
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (hExists :
      ∃ E : Set α,
        ∀ t : Set α, MeasurableSet t →
          ¬ (E =ᵐ[μ] t)) :
    ∃ E : Set α,
      ¬ MeasureTheory.NullMeasurableSet E μ := by
  rcases hExists with ⟨E, hE⟩
  exact ⟨E, not_nullMeasurableSet_of_not_ae_eq_measurableSet μ hE⟩

end MeasureTheory
