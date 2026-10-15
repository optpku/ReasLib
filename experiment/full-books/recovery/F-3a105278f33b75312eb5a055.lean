import Lean
import Mathlib
import Analysis2_Tao_2022.Chap07.Vitali
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3a105278f33b75312eb5a055



open scoped BigOperators

/-  By cardinality, there exists a subset of `ℝ` that is not measurable. -/

lemma recovered_0 :
    ∃ E : Set ℝ, ¬ MeasurableSet E := by
  first
  | exact _root_.exists_notMeasurableSet_real
  | solve | apply _root_.exists_notMeasurableSet_real <;> assumption

#print axioms recovered_0

lemma recovered_1
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (hIncomplete : ¬ μ.IsComplete) :
    ∃ E : Set α, μ E = 0 ∧ ¬ MeasurableSet E := by
  first
  | exact _root_.exists_zeroMeasure_notMeasurableSet_of_not_isComplete
  | solve | apply _root_.exists_zeroMeasure_notMeasurableSet_of_not_isComplete <;> assumption

#print axioms recovered_1

lemma recovered_2
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) {E : Set α}
    (hE_zero : μ E = 0) :
    μ.toOuterMeasure.IsCaratheodory E := by
  first
  | exact _root_.isCaratheodory_of_measure_eq_zero
  | solve | apply _root_.isCaratheodory_of_measure_eq_zero <;> assumption

#print axioms recovered_2

lemma recovered_3
    {E : Set ℝ}
    (hE : ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) :
    MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.isCaratheodory_implies_nullMeasurable_for_volume
  | solve | apply _root_.isCaratheodory_implies_nullMeasurable_for_volume <;> assumption

#print axioms recovered_3

lemma recovered_4
    {E : Set ℝ}
    (hNotAEEq :
      ∀ t : Set ℝ, MeasurableSet t →
        ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.nonNullMeasurable_of_notAEEq_any_measurable_for_volume
  | solve | apply _root_.nonNullMeasurable_of_notAEEq_any_measurable_for_volume <;> assumption

#print axioms recovered_4

lemma recovered_5
    (hExists :
      ∃ E : Set ℝ,
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.exists_nonNullMeasurableSet_for_volume_of_exists_notAEEq
  | solve | apply _root_.exists_nonNullMeasurableSet_for_volume_of_exists_notAEEq <;> assumption

#print axioms recovered_5

theorem recovered_6 :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.exists_nonNullMeasurableSet_volume_Icc_real
  | solve | apply _root_.exists_nonNullMeasurableSet_volume_Icc_real <;> assumption

#print axioms recovered_6



end Recovery_F_3a105278f33b75312eb5a055
