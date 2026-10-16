import Lean
import Mathlib
import Analysis2_Tao_2022.Chap07.section03_part1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1037173f329c326cfa358b58




open scoped BigOperators

section Chap07
section Section03

/-  Helper for Proposition 7.12: a countable family built from a two-piece split of a set. -/

def recovered_0 (E T : Set ℝ) : ℕ → Set ℝ :=
  fun n => if n = 0 then T ∩ E else if n = 1 then T \ E else ∅

/-  Helper for Proposition 7.12: a null-measurable set is Carathéodory measurable for the
associated outer measure. -/

example : @recovered_0 = @_root_.helperForProposition_7_12_twoPieceFamily := rfl
#print axioms recovered_0

lemma recovered_1
    (μ : MeasureTheory.Measure ℝ) {E : Set ℝ}
    (hE : MeasureTheory.NullMeasurableSet E μ) :
    μ.toOuterMeasure.IsCaratheodory E := by
  first
  | exact _root_.helperForProposition_7_12_nullMeasurable_implies_isCaratheodory
  | solve | apply _root_.helperForProposition_7_12_nullMeasurable_implies_isCaratheodory <;> assumption

#print axioms recovered_1

lemma recovered_2
    {E : Set ℝ}
    (hE : ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) :
    MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.helperForProposition_7_12_isCaratheodory_implies_nullMeasurable
  | solve | apply _root_.helperForProposition_7_12_isCaratheodory_implies_nullMeasurable <;> assumption

#print axioms recovered_2

lemma recovered_3
    {E : Set ℝ} :
    (¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) ↔
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.helperForProposition_7_12_not_isCaratheodory_iff_not_nullMeasurable
  | solve | apply _root_.helperForProposition_7_12_not_isCaratheodory_iff_not_nullMeasurable <;> assumption

#print axioms recovered_3

lemma recovered_4
    (hExists :
      ∃ E : Set ℝ,
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ∃ E : Set ℝ,
      ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E := by
  first
  | exact _root_.exists_not_caratheodory_of_exists_not_nullMeasurable
  | solve | apply _root_.exists_not_caratheodory_of_exists_not_nullMeasurable <;> assumption

#print axioms recovered_4

lemma recovered_5
    (hExists :
      ∃ E : Set ℝ,
        ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.exists_not_nullMeasurable_of_exists_not_caratheodory
  | solve | apply _root_.exists_not_nullMeasurable_of_exists_not_caratheodory <;> assumption

#print axioms recovered_5

lemma recovered_6
    :
    (∃ E : Set ℝ,
      ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) ↔
      (∃ E : Set ℝ,
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
  first
  | exact _root_.exists_not_caratheodory_iff_exists_not_nullMeasurable
  | solve | apply _root_.exists_not_caratheodory_iff_exists_not_nullMeasurable <;> assumption

#print axioms recovered_6

lemma recovered_7 :
    ∃ E : Set ℝ, ¬ MeasurableSet E := by
  first
  | exact _root_.helperForProposition_7_12_exists_notMeasurableSet_real
  | solve | apply _root_.helperForProposition_7_12_exists_notMeasurableSet_real <;> assumption

#print axioms recovered_7

lemma recovered_8
    (hExists :
      ∃ E : Set ℝ,
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.exists_not_nullMeasurable_Icc_of_exists_not_nullMeasurable
  | solve | apply _root_.exists_not_nullMeasurable_Icc_of_exists_not_nullMeasurable <;> assumption

#print axioms recovered_8

lemma recovered_9
    [((MeasureTheory.volume : MeasureTheory.Measure ℝ).IsComplete)] :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.exists_not_nullMeasurable_of_complete
  | solve | apply _root_.exists_not_nullMeasurable_of_complete <;> assumption

#print axioms recovered_9

lemma recovered_10
    (μ : MeasureTheory.Measure ℝ) [μ.IsComplete] {E : Set ℝ}
    (hE_not_measurable : ¬ MeasurableSet E) :
    ∀ t : Set ℝ, MeasurableSet t → ¬ (E =ᵐ[μ] t) := by
  first
  | exact _root_.not_ae_eq_any_measurable_of_not_measurable_of_complete
  | solve | apply _root_.not_ae_eq_any_measurable_of_not_measurable_of_complete <;> assumption

#print axioms recovered_10

lemma recovered_11
    (μ : MeasureTheory.Measure ℝ) [μ.IsComplete]
    (hExists : ∃ E : Set ℝ, ¬ MeasurableSet E) :
    ∃ E : Set ℝ, ∀ t : Set ℝ, MeasurableSet t → ¬ (E =ᵐ[μ] t) := by
  first
  | exact _root_.exists_not_ae_eq_measurable_of_exists_not_measurable_complete
  | solve | apply _root_.exists_not_ae_eq_measurable_of_exists_not_measurable_complete <;> assumption

#print axioms recovered_11

lemma recovered_12
    [((MeasureTheory.volume : MeasureTheory.Measure ℝ).IsComplete)] :
    ∃ E : Set ℝ,
      ∀ t : Set ℝ, MeasurableSet t →
        ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  first
  | exact _root_.exists_not_ae_eq_any_measurable_of_complete
  | solve | apply _root_.exists_not_ae_eq_any_measurable_of_complete <;> assumption

#print axioms recovered_12

lemma recovered_13
    {E : Set ℝ}
    (hNotAEEq :
      ∀ t : Set ℝ, MeasurableSet t →
        ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.not_nullMeasurable_of_not_ae_eq_any_measurable
  | solve | apply _root_.not_nullMeasurable_of_not_ae_eq_any_measurable <;> assumption

#print axioms recovered_13

lemma recovered_14
    {E : Set ℝ}
    (hE :
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ∀ t : Set ℝ, MeasurableSet t →
      ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  first
  | exact _root_.not_ae_eq_any_measurable_of_not_nullMeasurable
  | solve | apply _root_.not_ae_eq_any_measurable_of_not_nullMeasurable <;> assumption

#print axioms recovered_14

lemma recovered_15
    {E : Set ℝ} :
    (∀ t : Set ℝ, MeasurableSet t →
      ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) ↔
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.not_ae_eq_any_measurable_iff_not_nullMeasurable
  | solve | apply _root_.not_ae_eq_any_measurable_iff_not_nullMeasurable <;> assumption

#print axioms recovered_15

lemma recovered_16
    :
    (∃ E : Set ℝ,
      ∀ t : Set ℝ, MeasurableSet t →
        ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) ↔
      (∃ E : Set ℝ,
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
  first
  | exact _root_.exists_not_ae_eq_any_measurable_iff_exists_not_nullMeasurable
  | solve | apply _root_.exists_not_ae_eq_any_measurable_iff_exists_not_nullMeasurable <;> assumption

#print axioms recovered_16

lemma recovered_17
    (hExists :
      ∃ E : Set ℝ,
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.exists_not_nullMeasurable_of_exists_not_ae_eq_measurable
  | solve | apply _root_.exists_not_nullMeasurable_of_exists_not_ae_eq_measurable <;> assumption

#print axioms recovered_17

lemma recovered_18
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ∀ t : Set ℝ, MeasurableSet t →
            ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ∃ E : Set ℝ,
      ∀ t : Set ℝ, MeasurableSet t →
        ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  first
  | exact _root_.exists_not_ae_eq_any_measurable_of_exists_IccWitness
  | solve | apply _root_.exists_not_ae_eq_any_measurable_of_exists_IccWitness <;> assumption

#print axioms recovered_18

lemma recovered_19
    (hExists :
      ∃ E : Set ℝ,
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  first
  | exact _root_.exists_IccWitness_of_exists_not_ae_eq_any_measurable
  | solve | apply _root_.exists_IccWitness_of_exists_not_ae_eq_any_measurable <;> assumption

#print axioms recovered_19

lemma recovered_20
    :
    (∃ E : Set ℝ,
      ∀ t : Set ℝ, MeasurableSet t →
        ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) ↔
      (∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ∀ t : Set ℝ, MeasurableSet t →
            ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) := by
  first
  | exact _root_.exists_not_ae_eq_any_measurable_iff_exists_IccWitness
  | solve | apply _root_.exists_not_ae_eq_any_measurable_iff_exists_IccWitness <;> assumption

#print axioms recovered_20

lemma recovered_21
    [((MeasureTheory.volume : MeasureTheory.Measure ℝ).IsComplete)] :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  first
  | exact _root_.exists_IccWitness_not_ae_eq_any_measurable_of_complete
  | solve | apply _root_.exists_IccWitness_not_ae_eq_any_measurable_of_complete <;> assumption

#print axioms recovered_21

lemma recovered_22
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
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.exists_not_nullMeasurable_Icc_of_exists_strictSplit_Icc
  | solve | apply _root_.exists_not_nullMeasurable_Icc_of_exists_strictSplit_Icc <;> assumption

#print axioms recovered_22

def recovered_23 (A : Set ℝ) : Set ℝ :=
  (MeasureTheory.toMeasurable (MeasureTheory.volume : MeasureTheory.Measure ℝ) A) ∩
    Set.Icc (0 : ℝ) 1

/-  Helper for Proposition 7.12: full-outer-measure candidate built from a set inside
`Set.Icc (0 : ℝ) 1`. -/

example : @recovered_23 = @_root_.helperForProposition_7_12_IccMeasurableHull := rfl
#print axioms recovered_23

def recovered_24 (A : Set ℝ) : Set ℝ :=
  A ∪ ((Set.Icc (0 : ℝ) 1) \ helperForProposition_7_12_IccMeasurableHull A)

/-  Helper for Proposition 7.12: for `A ⊆ Set.Icc (0 : ℝ) 1`, the measurable-hull construction
stays in the interval, has full Lebesgue outer measure there, and has explicit interval
complement. -/

example : @recovered_24 = @_root_.helperForProposition_7_12_IccFullOuterMeasureCandidate := rfl
#print axioms recovered_24

lemma recovered_25
    {A : Set ℝ} (hA_subset_Icc : A ⊆ Set.Icc (0 : ℝ) 1) :
    helperForProposition_7_12_IccFullOuterMeasureCandidate A ⊆ Set.Icc (0 : ℝ) 1 ∧
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
          (helperForProposition_7_12_IccFullOuterMeasureCandidate A) =
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) ∧
      (Set.Icc (0 : ℝ) 1 \ helperForProposition_7_12_IccFullOuterMeasureCandidate A) =
        helperForProposition_7_12_IccMeasurableHull A \ A := by
  first
  | exact _root_.helperForProposition_7_12_IccFullOuterMeasureCandidate_properties
  | solve | apply _root_.helperForProposition_7_12_IccFullOuterMeasureCandidate_properties <;> assumption

#print axioms recovered_25

lemma recovered_26
    {A : Set ℝ}
    (hA_subset_Icc : A ⊆ Set.Icc (0 : ℝ) 1)
    (hA_nonNull :
      ¬ MeasureTheory.NullMeasurableSet A (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    0 <
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
        ((Set.Icc (0 : ℝ) 1) \ helperForProposition_7_12_IccFullOuterMeasureCandidate A) := by
  first
  | exact _root_.positiveComplement_of_not_nullMeasurable_IccFull
  | solve | apply _root_.positiveComplement_of_not_nullMeasurable_IccFull <;> assumption

#print axioms recovered_26

lemma recovered_27
    (hExists :
      ∃ A : Set ℝ,
        A ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet A (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) E =
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) ∧
        0 <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) \ E) := by
  first
  | exact _root_.exists_Icc_full_posCompl_of_exists_not_nullMeasurable_Icc
  | solve | apply _root_.exists_Icc_full_posCompl_of_exists_not_nullMeasurable_Icc <;> assumption

#print axioms recovered_27

lemma recovered_28
    (hExists :
      ∃ A : Set ℝ,
        A ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet A (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.exists_not_nullMeasurable_of_exists_not_nullMeasurable_Icc
  | solve | apply _root_.exists_not_nullMeasurable_of_exists_not_nullMeasurable_Icc <;> assumption

#print axioms recovered_28

lemma recovered_29
    :
    (∃ A : Set ℝ,
      A ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet A (MeasureTheory.volume : MeasureTheory.Measure ℝ)) ↔
      (∃ E : Set ℝ,
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
  first
  | exact _root_.exists_not_nullMeasurable_Icc_iff_exists_not_nullMeasurable
  | solve | apply _root_.exists_not_nullMeasurable_Icc_iff_exists_not_nullMeasurable <;> assumption

#print axioms recovered_29

lemma recovered_30
    :
    (∃ A : Set ℝ,
      A ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet A (MeasureTheory.volume : MeasureTheory.Measure ℝ)) ↔
      (∃ E : Set ℝ,
        ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) := by
  first
  | exact _root_.exists_not_nullMeasurable_Icc_iff_exists_not_caratheodory
  | solve | apply _root_.exists_not_nullMeasurable_Icc_iff_exists_not_caratheodory <;> assumption

#print axioms recovered_30

lemma recovered_31
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) {E : Set α}
    (hE_zero : μ E = 0) :
    μ.toOuterMeasure.IsCaratheodory E := by
  first
  | exact _root_.helperForProposition_7_12_isCaratheodory_of_measure_eq_zero
  | solve | apply _root_.helperForProposition_7_12_isCaratheodory_of_measure_eq_zero <;> assumption

#print axioms recovered_31

lemma recovered_32
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (hIncomplete : ¬ μ.IsComplete) :
    ∃ E : Set α, μ E = 0 ∧ ¬ MeasurableSet E := by
  first
  | exact _root_.exists_zeroMeasure_not_measurable_of_not_complete
  | solve | apply _root_.exists_zeroMeasure_not_measurable_of_not_complete <;> assumption

#print axioms recovered_32

lemma recovered_33
    [((MeasureTheory.volume : MeasureTheory.Measure ℝ).IsComplete)]
    (hExists : ∃ E : Set ℝ, ¬ MeasurableSet E) :
    ∃ E : Set ℝ,
      ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E := by
  first
  | exact _root_.exists_not_caratheodory_of_exists_not_measurable_of_complete
  | solve | apply _root_.exists_not_caratheodory_of_exists_not_measurable_of_complete <;> assumption

#print axioms recovered_33

lemma recovered_34
    [((MeasureTheory.volume : MeasureTheory.Measure ℝ).IsComplete)] :
    ∃ E : Set ℝ,
      ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E := by
  first
  | exact _root_.exists_not_caratheodory_of_complete
  | solve | apply _root_.exists_not_caratheodory_of_complete <;> assumption

#print axioms recovered_34

theorem recovered_35 :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.exists_not_nullMeasurable_Icc_upstream
  | solve | apply _root_.exists_not_nullMeasurable_Icc_upstream <;> assumption

#print axioms recovered_35

theorem recovered_36 :
    ∃ E : Set ℝ,
      ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E := by
  first
  | exact _root_.upstream_exists_not_caratheodory
  | solve | apply _root_.upstream_exists_not_caratheodory <;> assumption

#print axioms recovered_36

theorem recovered_37 :
    ∃ A : Set ℝ,
      A ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet A (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.upstream_exists_not_nullMeasurable_Icc
  | solve | apply _root_.upstream_exists_not_nullMeasurable_Icc <;> assumption

#print axioms recovered_37

theorem recovered_38 :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  first
  | exact _root_.upstream_exists_not_nullMeasurable
  | solve | apply _root_.upstream_exists_not_nullMeasurable <;> assumption

#print axioms recovered_38

lemma recovered_39
    (hExists :
      ∃ E : Set ℝ,
        ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) E =
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) ∧
        0 <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) \ E) := by
  first
  | exact _root_.exists_Icc_full_posCompl_of_exists_not_caratheodory
  | solve | apply _root_.exists_Icc_full_posCompl_of_exists_not_caratheodory <;> assumption

#print axioms recovered_39

theorem recovered_40 :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) E =
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) ∧
        0 <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) \ E) := by
  first
  | exact _root_.upstream_exists_Icc_full_posCompl
  | solve | apply _root_.upstream_exists_Icc_full_posCompl <;> assumption

#print axioms recovered_40

lemma recovered_41
    (hExists :
      ∃ E : Set ℝ,
        ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) \ E) := by
  first
  | exact _root_.exists_strictSplit_Icc_of_exists_not_caratheodory
  | solve | apply _root_.exists_strictSplit_Icc_of_exists_not_caratheodory <;> assumption

#print axioms recovered_41

theorem recovered_42 :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) \ E) := by
  first
  | exact _root_.upstream_exists_strictSplit_Icc
  | solve | apply _root_.upstream_exists_strictSplit_Icc <;> assumption

#print axioms recovered_42

lemma recovered_43
    {E : Set ℝ}
    (hStrict :
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) ∩ E) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) \ E)) :
    0 <
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
        ((Set.Icc (0 : ℝ) 1) \ E) := by
  first
  | exact _root_.positiveComplement_of_strictSplit_Icc
  | solve | apply _root_.positiveComplement_of_strictSplit_Icc <;> assumption

#print axioms recovered_43

lemma recovered_44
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
        0 <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) \ E) := by
  first
  | exact _root_.exists_positiveComplement_of_exists_strictSplit_Icc
  | solve | apply _root_.exists_positiveComplement_of_exists_strictSplit_Icc <;> assumption

#print axioms recovered_44
end Section03
end Chap07



end Recovery_F_1037173f329c326cfa358b58
