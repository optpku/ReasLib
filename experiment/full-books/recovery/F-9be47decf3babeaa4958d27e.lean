import Lean
import Mathlib
import Analysis2_Tao_2022.Chap07.section03_part2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9be47decf3babeaa4958d27e




open scoped BigOperators

section Chap07
section Section03

/-  Helper for Proposition 7.12: any fixed-interval strict-split witness on `Set.Icc (0 : ℝ) 1`
is, in particular, a global strict-split witness for Lebesgue outer measure. -/

lemma recovered_0
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) ∩ E) +
              ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) \ E)) :
    ∃ E T : Set ℝ,
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E) := by
  first
  | exact _root_.exists_splitWitness_of_exists_IccSplit
  | solve | apply _root_.exists_splitWitness_of_exists_IccSplit <;> assumption

#print axioms recovered_0

lemma recovered_1
    :
    (∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) \ E)) ↔
      (∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) E +
              ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) \ E)) := by
  first
  | exact _root_.exists_IccSplit_iff_interSimplified
  | solve | apply _root_.exists_IccSplit_iff_interSimplified <;> assumption

#print axioms recovered_1

lemma recovered_2
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) E =
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) ∧
          0 <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) \ E)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) \ E) := by
  first
  | exact _root_.exists_IccSplit_of_exists_IccFullPosCompl
  | solve | apply _root_.exists_IccSplit_of_exists_IccFullPosCompl <;> assumption

#print axioms recovered_2

lemma recovered_3
    [((MeasureTheory.volume : MeasureTheory.Measure ℝ).IsComplete)] :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.exists_not_nullMeasurable_volume_Icc_of_isComplete
  | solve | apply _root_.exists_not_nullMeasurable_volume_Icc_of_isComplete <;> assumption

#print axioms recovered_3

lemma recovered_4
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) E =
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) ∧
          0 <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) \ E)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.exists_not_nullMeasurable_volume_Icc_of_exists_IccFullPosCompl
  | solve | apply _root_.exists_not_nullMeasurable_volume_Icc_of_exists_IccFullPosCompl <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.helperForProposition_7_12_prereq_exists_nonNullMeasurableSet_volume_Icc
  | solve | apply _root_.helperForProposition_7_12_prereq_exists_nonNullMeasurableSet_volume_Icc <;> assumption

#print axioms recovered_5

lemma recovered_6
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) \ E) := by
  first
  | exact _root_.exists_IccSplit_of_exists_not_nullMeasurable_volume_Icc
  | solve | apply _root_.exists_IccSplit_of_exists_not_nullMeasurable_volume_Icc <;> assumption

#print axioms recovered_6

lemma recovered_7
    :
    (∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) \ E)) ↔
      (∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
  first
  | exact _root_.exists_IccSplit_iff_exists_not_nullMeasurable_volume_Icc
  | solve | apply _root_.exists_IccSplit_iff_exists_not_nullMeasurable_volume_Icc <;> assumption

#print axioms recovered_7

lemma recovered_8
    :
    (∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) \ E)) ↔
      (∃ E : Set ℝ,
        ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) := by
  first
  | exact _root_.exists_IccSplit_iff_exists_not_caratheodory
  | solve | apply _root_.exists_IccSplit_iff_exists_not_caratheodory <;> assumption

#print axioms recovered_8

lemma recovered_9
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) ∩ E) +
              ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) \ E)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  first
  | exact _root_.exists_IccWitness_notAeEq_any_measurable_of_exists_IccSplit
  | solve | apply _root_.exists_IccWitness_notAeEq_any_measurable_of_exists_IccSplit <;> assumption

#print axioms recovered_9

lemma recovered_10
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) ∩ E) +
              ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) \ E)) :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.exists_not_nullMeasurable_of_exists_IccSplit
  | solve | apply _root_.exists_not_nullMeasurable_of_exists_IccSplit <;> assumption

#print axioms recovered_10

theorem recovered_11 :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  first
  | exact _root_.exists_set_notAeEq_measurable_volume_Icc
  | solve | apply _root_.exists_set_notAeEq_measurable_volume_Icc <;> assumption

#print axioms recovered_11

theorem recovered_12 :
    ∃ E : Set ℝ,
      ∀ t : Set ℝ, MeasurableSet t →
        ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  first
  | exact _root_.prereqForProposition_7_12_exists_set_notAEEq_any_measurableSet_volume
  | solve | apply _root_.prereqForProposition_7_12_exists_set_notAEEq_any_measurableSet_volume <;> assumption

#print axioms recovered_12

lemma recovered_13
    :
    (∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) ↔
      (∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
  first
  | exact _root_.exists_IccWitness_notAeEq_any_measurable_iff_exists_IccNotNullMeasurable
  | solve | apply _root_.exists_IccWitness_notAeEq_any_measurable_iff_exists_IccNotNullMeasurable <;> assumption

#print axioms recovered_13

lemma recovered_14
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ∀ t : Set ℝ, MeasurableSet t →
            ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.exists_IccNotNullMeasurable_of_exists_IccWitness_notAeEq
  | solve | apply _root_.exists_IccNotNullMeasurable_of_exists_IccWitness_notAeEq <;> assumption

#print axioms recovered_14

lemma recovered_15
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  first
  | exact _root_.exists_IccWitness_notAeEq_any_measurable_of_exists_IccNotNullMeasurable
  | solve | apply _root_.exists_IccWitness_notAeEq_any_measurable_of_exists_IccNotNullMeasurable <;> assumption

#print axioms recovered_15

lemma recovered_16
    :
    (∃ E : Set ℝ,
      ∀ t : Set ℝ, MeasurableSet t →
        ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) ↔
      (∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
  first
  | exact _root_.exists_set_notAeEq_measurable_volume_iff_exists_IccNotNullMeasurable
  | solve | apply _root_.exists_set_notAeEq_measurable_volume_iff_exists_IccNotNullMeasurable <;> assumption

#print axioms recovered_16

theorem recovered_17 :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.prereqForProposition_7_12_exists_nonNullMeasurableSet_volume_Icc_direct
  | solve | apply _root_.prereqForProposition_7_12_exists_nonNullMeasurableSet_volume_Icc_direct <;> assumption

#print axioms recovered_17

lemma recovered_18
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ∃ E : Set ℝ,
      ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E := by
  first
  | exact _root_.exists_not_caratheodory_of_exists_IccNotNullMeasurable
  | solve | apply _root_.exists_not_caratheodory_of_exists_IccNotNullMeasurable <;> assumption

#print axioms recovered_18

lemma recovered_19
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ∀ t : Set ℝ, MeasurableSet t →
            ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.exists_not_nullMeasurable_of_exists_IccWitness_notAeEq
  | solve | apply _root_.exists_not_nullMeasurable_of_exists_IccWitness_notAeEq <;> assumption

#print axioms recovered_19

lemma recovered_20 :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.helperForProposition_7_12_exists_nonNullMeasurableSet_for_volume
  | solve | apply _root_.helperForProposition_7_12_exists_nonNullMeasurableSet_for_volume <;> assumption

#print axioms recovered_20

lemma recovered_21
    (hExists :
      ∃ E : Set ℝ,
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ∃ E T : Set ℝ,
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E) := by
  first
  | exact _root_.exists_splitWitness_of_exists_not_nullMeasurable
  | solve | apply _root_.exists_splitWitness_of_exists_not_nullMeasurable <;> assumption

#print axioms recovered_21

lemma recovered_22
    (hExists :
      ∃ E T : Set ℝ,
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E)) :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.exists_not_nullMeasurable_of_exists_splitWitness
  | solve | apply _root_.exists_not_nullMeasurable_of_exists_splitWitness <;> assumption

#print axioms recovered_22

lemma recovered_23
    :
    (∃ E T : Set ℝ,
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E)) ↔
      (∃ E : Set ℝ,
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
  first
  | exact _root_.exists_splitWitness_iff_exists_not_nullMeasurable
  | solve | apply _root_.exists_splitWitness_iff_exists_not_nullMeasurable <;> assumption

#print axioms recovered_23

lemma recovered_24
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ∀ t : Set ℝ, MeasurableSet t →
            ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ∃ E T : Set ℝ,
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E) := by
  first
  | exact _root_.exists_splitWitness_of_exists_IccWitness_notAeEq
  | solve | apply _root_.exists_splitWitness_of_exists_IccWitness_notAeEq <;> assumption

#print axioms recovered_24

lemma recovered_25 :
    ∃ E T : Set ℝ,
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E) := by
  first
  | exact _root_.exists_splitWitness
  | solve | apply _root_.exists_splitWitness <;> assumption

#print axioms recovered_25

lemma recovered_26
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ∀ t : Set ℝ, MeasurableSet t →
            ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ∃ E : Set ℝ,
      ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E := by
  first
  | exact _root_.exists_not_caratheodory_of_exists_IccWitness_notAeEq
  | solve | apply _root_.exists_not_caratheodory_of_exists_IccWitness_notAeEq <;> assumption

#print axioms recovered_26

lemma recovered_27 :
    ∃ E : Set ℝ,
      ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E := by
  first
  | exact _root_.helperForProposition_7_12_exists_nonCaratheodorySet
  | solve | apply _root_.helperForProposition_7_12_exists_nonCaratheodorySet <;> assumption

#print axioms recovered_27

lemma recovered_28 {m : MeasureTheory.OuterMeasure ℝ} {E : Set ℝ}
    (hE : ¬ m.IsCaratheodory E) :
    ∃ T : Set ℝ, m T < m (T ∩ E) + m (T \ E) := by
  first
  | exact _root_.helperForProposition_7_12_exists_strictSplit
  | solve | apply _root_.helperForProposition_7_12_exists_strictSplit <;> assumption

#print axioms recovered_28

lemma recovered_29 :
    ∃ E T : Set ℝ,
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E) := by
  first
  | exact _root_.helperForProposition_7_12_exists_strictSplit_for_volumeOuterMeasure
  | solve | apply _root_.helperForProposition_7_12_exists_strictSplit_for_volumeOuterMeasure <;> assumption

#print axioms recovered_29

lemma recovered_30
    {m : MeasureTheory.OuterMeasure ℝ} {E T : Set ℝ}
    (hStrict : m T < m (T ∩ E) + m (T \ E)) :
    ¬ m.IsCaratheodory E := by
  first
  | exact _root_.helperForProposition_7_12_strictSplit_implies_nonCaratheodory
  | solve | apply _root_.helperForProposition_7_12_strictSplit_implies_nonCaratheodory <;> assumption

#print axioms recovered_30

lemma recovered_31
    {m : MeasureTheory.OuterMeasure ℝ} {E : Set ℝ} :
    (¬ m.IsCaratheodory E) ↔ ∃ T : Set ℝ, m T < m (T ∩ E) + m (T \ E) := by
  first
  | exact _root_.helperForProposition_7_12_nonCaratheodory_iff_exists_strictSplit
  | solve | apply _root_.helperForProposition_7_12_nonCaratheodory_iff_exists_strictSplit <;> assumption

#print axioms recovered_31

lemma recovered_32 (E T : Set ℝ) :
    Pairwise
        (fun i j : ℕ =>
          Disjoint (helperForProposition_7_12_twoPieceFamily E T i)
            (helperForProposition_7_12_twoPieceFamily E T j)) ∧
      (⋃ n : ℕ, helperForProposition_7_12_twoPieceFamily E T n) = T := by
  first
  | exact _root_.helperForProposition_7_12_pairwiseDisjointFamilyFromTwoPieces
  | solve | apply _root_.helperForProposition_7_12_pairwiseDisjointFamilyFromTwoPieces <;> assumption

#print axioms recovered_32

lemma recovered_33 (m : MeasureTheory.OuterMeasure ℝ)
    (E T : Set ℝ) :
    (∑' n : ℕ, m (helperForProposition_7_12_twoPieceFamily E T n)) =
      m (T ∩ E) + m (T \ E) := by
  first
  | exact _root_.helperForProposition_7_12_tsumFamilyFromTwoPieces
  | solve | apply _root_.helperForProposition_7_12_tsumFamilyFromTwoPieces <;> assumption

#print axioms recovered_33

lemma recovered_34 (m : MeasureTheory.OuterMeasure ℝ)
    (E T : Set ℝ) (hStrict : m T < m (T ∩ E) + m (T \ E)) :
    m (⋃ n : ℕ, helperForProposition_7_12_twoPieceFamily E T n) ≠
      ∑' n : ℕ, m (helperForProposition_7_12_twoPieceFamily E T n) := by
  first
  | exact _root_.helperForProposition_7_12_notEq_from_strictSplit
  | solve | apply _root_.helperForProposition_7_12_notEq_from_strictSplit <;> assumption

#print axioms recovered_34

lemma recovered_35
    {E T : Set ℝ}
    (hStrict :
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E)) :
    ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.nonNullMeasurable_of_splitWitness
  | solve | apply _root_.nonNullMeasurable_of_splitWitness <;> assumption

#print axioms recovered_35

lemma recovered_36
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ∀ t : Set ℝ, MeasurableSet t →
            ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ∃ E T : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E) := by
  first
  | exact _root_.exists_IccSplit_of_exists_IccWitness_notAeEq
  | solve | apply _root_.exists_IccSplit_of_exists_IccWitness_notAeEq <;> assumption

#print axioms recovered_36

lemma recovered_37
    (hExists :
      ∃ E T : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
              ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  first
  | exact _root_.exists_IccWitness_notAeEq_of_exists_IccSplit
  | solve | apply _root_.exists_IccWitness_notAeEq_of_exists_IccSplit <;> assumption

#print axioms recovered_37

lemma recovered_38
    :
    (∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) ↔
      (∃ E T : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
              ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E)) := by
  first
  | exact _root_.exists_IccWitness_notAeEq_iff_exists_IccSplit
  | solve | apply _root_.exists_IccWitness_notAeEq_iff_exists_IccSplit <;> assumption

#print axioms recovered_38

lemma recovered_39
    (hExists :
      ∃ E T : Set ℝ,
        T ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
              ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E)) :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.exists_not_nullMeasurable_of_exists_splitWitness_volume_Icc
  | solve | apply _root_.exists_not_nullMeasurable_of_exists_splitWitness_volume_Icc <;> assumption

#print axioms recovered_39

lemma recovered_40
    (hExists :
      ∃ E T : Set ℝ,
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E)) :
    ∃ A : ℕ → Set ℝ,
      Pairwise (fun i j : ℕ => Disjoint (A i) (A j)) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (⋃ j : ℕ, A j) ≠
          ∑' j : ℕ, ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (A j) := by
  first
  | exact _root_.exists_family_of_exists_splitWitness
  | solve | apply _root_.exists_family_of_exists_splitWitness <;> assumption

#print axioms recovered_40

theorem recovered_41 :
    ∃ A : ℕ → Set ℝ,
      Pairwise (fun i j : ℕ => Disjoint (A i) (A j)) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (⋃ j : ℕ, A j) ≠
          ∑' j : ℕ, ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (A j) := by
  first
  | exact _root_.proposition_7_12
  | solve | apply _root_.proposition_7_12 <;> assumption

#print axioms recovered_41

def recovered_42 (E T : Set ℝ) : Fin 2 → Set ℝ :=
  fun i => if (i : ℕ) = 0 then T ∩ E else T \ E

/-  Helper for Proposition 7.13: the two-piece `Fin 2` family is pairwise disjoint. -/

example : @recovered_42 = @_root_.helperForProposition_7_13_twoPieceFamilyFin := rfl
#print axioms recovered_42

lemma recovered_43
    (E T : Set ℝ) :
    Pairwise
      (fun i j : Fin 2 =>
        Disjoint
          (helperForProposition_7_13_twoPieceFamilyFin E T i)
          (helperForProposition_7_13_twoPieceFamilyFin E T j)) := by
  first
  | exact _root_.helperForProposition_7_13_pairwiseDisjoint_twoPieceFamilyFin
  | solve | apply _root_.helperForProposition_7_13_pairwiseDisjoint_twoPieceFamilyFin <;> assumption

#print axioms recovered_43

lemma recovered_44
    (m : MeasureTheory.OuterMeasure ℝ) (E T : Set ℝ) :
    m (⋃ j : Fin 2, helperForProposition_7_13_twoPieceFamilyFin E T j) = m T ∧
      (∑ j : Fin 2, m (helperForProposition_7_13_twoPieceFamilyFin E T j)) =
        m (T ∩ E) + m (T \ E) := by
  first
  | exact _root_.helperForProposition_7_13_union_and_sum_twoPieceFamilyFin
  | solve | apply _root_.helperForProposition_7_13_union_and_sum_twoPieceFamilyFin <;> assumption

#print axioms recovered_44

lemma recovered_45
    (m : MeasureTheory.OuterMeasure ℝ) (E T : Set ℝ)
    (hStrict : m T < m (T ∩ E) + m (T \ E)) :
    m (⋃ j : Fin 2, helperForProposition_7_13_twoPieceFamilyFin E T j) ≠
      ∑ j : Fin 2, m (helperForProposition_7_13_twoPieceFamilyFin E T j) := by
  first
  | exact _root_.helperForProposition_7_13_notEq_from_strictSplit_fin
  | solve | apply _root_.helperForProposition_7_13_notEq_from_strictSplit_fin <;> assumption

#print axioms recovered_45

theorem recovered_46 :
    ∃ n : ℕ,
      ∃ A : Fin n → Set ℝ,
        Pairwise (fun i j : Fin n => Disjoint (A i) (A j)) ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (⋃ j : Fin n, A j) ≠
            ∑ j : Fin n, ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (A j) := by
  first
  | exact _root_.proposition_7_13
  | solve | apply _root_.proposition_7_13 <;> assumption

#print axioms recovered_46
end Section03
end Chap07



end Recovery_F_9be47decf3babeaa4958d27e
