import Lean
import Mathlib
import Analysis2_Tao_2022.Chap07.section05_part2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_de94ebe94e9b49c063f55cc1




section Chap07
section Section05

/-  Real-valued version of the textbook Lebesgue measurability predicate on a subset `Ω ⊆ ℝ^n`. -/

def recovered_0 (n : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (g : Ω → ℝ) : Prop :=
  MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) ∧
    ∀ V : Set ℝ, IsOpen V →
      ∃ E : Set (EuclideanSpace ℝ (Fin n)),
        MeasureTheory.NullMeasurableSet E
            (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) ∧
          Subtype.val '' (g ⁻¹' V) = Ω ∩ E

/-  Helper for Theorem 7.3: every coordinate of a Lebesgue measurable vector map is
Lebesgue measurable as a scalar map. -/

example : @recovered_0 = @_root_.IsLebesgueMeasurableScalarFunction := rfl
#print axioms recovered_0

lemma recovered_1
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (hf : IsLebesgueMeasurableFunction n m Ω f) :
    ∀ j : Fin m, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j) := by
  first
  | exact _root_.helperForTheorem_7_3_coordinateFunctions_of_isLebesgueMeasurableFunction
  | solve | apply _root_.helperForTheorem_7_3_coordinateFunctions_of_isLebesgueMeasurableFunction <;> assumption

#print axioms recovered_1

lemma recovered_2
    {n m : ℕ} (hm : 0 < m) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (hcoord : ∀ j : Fin m, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) :
    MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  first
  | exact _root_.helperForTheorem_7_3_nullMeasurableSet_of_coordinateFunctions
  | solve | apply _root_.helperForTheorem_7_3_nullMeasurableSet_of_coordinateFunctions <;> assumption

#print axioms recovered_2

lemma recovered_3
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (a b : Fin m → ℝ) :
    Subtype.val '' (f ⁻¹' {x : EuclideanSpace ℝ (Fin m) |
      ∀ i : Fin m, a i < x i ∧ x i < b i}) =
      Ω ∩ Set.iInter (fun i : Fin m =>
        Subtype.val '' ((fun x => f x i) ⁻¹' Set.Ioo (a i) (b i))) := by
  first
  | exact _root_.helperForTheorem_7_3_preimage_openBox_eq_iInter_coordinatePreimages
  | solve | apply _root_.helperForTheorem_7_3_preimage_openBox_eq_iInter_coordinatePreimages <;> assumption

#print axioms recovered_3

lemma recovered_4
    {n m : ℕ} (hm : 0 < m) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (hcoord : ∀ j : Fin m, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) :
    IsLebesgueMeasurableFunction n m Ω f := by
  first
  | exact _root_.helperForTheorem_7_3_isLebesgueMeasurableFunction_of_coordinateFunctions
  | solve | apply _root_.helperForTheorem_7_3_isLebesgueMeasurableFunction_of_coordinateFunctions <;> assumption

#print axioms recovered_4

theorem recovered_5
    {n m : ℕ} (hm : 0 < m) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)} :
    IsLebesgueMeasurableFunction n m Ω f ↔
      ∀ j : Fin m, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j) := by
  first
  | exact _root_.helperForTheorem_7_3_iff_coordinateFunctions_of_pos
  | solve | apply _root_.helperForTheorem_7_3_iff_coordinateFunctions_of_pos <;> assumption

#print axioms recovered_5

theorem recovered_6
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)} :
    IsLebesgueMeasurableFunction n m Ω f ↔
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) ∧
      ∀ j : Fin m, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j) := by
  first
  | exact _root_.helperForTheorem_7_3_iff_coordinateFunctions_with_nullMeasurableSet
  | solve | apply _root_.helperForTheorem_7_3_iff_coordinateFunctions_with_nullMeasurableSet <;> assumption

#print axioms recovered_6

theorem recovered_7
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)} :
    ((0 < m) ∨
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) →
      (IsLebesgueMeasurableFunction n m Ω f ↔
        ∀ j : Fin m, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) := by
  first
  | exact _root_.isLebesgueMeasurableFunction_iff_coords_of_pos_or_nullMeasurableSet
  | solve | apply _root_.isLebesgueMeasurableFunction_iff_coords_of_pos_or_nullMeasurableSet <;> assumption

#print axioms recovered_7

lemma recovered_8
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    IsLebesgueMeasurableFunction n 0 Ω f ↔
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  first
  | exact _root_.helperForTheorem_7_3_iff_nullMeasurableSet_zeroCodomain
  | solve | apply _root_.helperForTheorem_7_3_iff_nullMeasurableSet_zeroCodomain <;> assumption

#print axioms recovered_8

lemma recovered_9
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j) := by
  first
  | exact _root_.helperForTheorem_7_3_coordinateFunctions_zeroCodomain
  | solve | apply _root_.helperForTheorem_7_3_coordinateFunctions_zeroCodomain <;> assumption

#print axioms recovered_9

lemma recovered_10
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hcoord1 hcoord2 :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) :
    hcoord1 = hcoord2 := by
  first
  | exact _root_.helperForTheorem_7_3_coordinateFunctions_zeroCodomain_subsingleton
  | solve | apply _root_.helperForTheorem_7_3_coordinateFunctions_zeroCodomain_subsingleton <;> assumption

#print axioms recovered_10

lemma recovered_11
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) ↔ True := by
  first
  | exact _root_.helperForTheorem_7_3_coordinateFunctions_zeroCodomain_iff_true
  | solve | apply _root_.helperForTheorem_7_3_coordinateFunctions_zeroCodomain_iff_true <;> assumption

#print axioms recovered_11

lemma recovered_12
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    (IsLebesgueMeasurableFunction n 0 Ω f ↔
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) ↔
      IsLebesgueMeasurableFunction n 0 Ω f := by
  first
  | exact _root_.helperForTheorem_7_3_target_zeroCod_iff_measurable
  | solve | apply _root_.helperForTheorem_7_3_target_zeroCod_iff_measurable <;> assumption

#print axioms recovered_12

lemma recovered_13
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    ((∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
      IsLebesgueMeasurableFunction n 0 Ω f) ↔
      (True →
        MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) := by
  first
  | exact _root_.helperForTheorem_7_3_reverse_zeroCodomain_reduces_to_nullMeasurableSet
  | solve | apply _root_.helperForTheorem_7_3_reverse_zeroCodomain_reduces_to_nullMeasurableSet <;> assumption

#print axioms recovered_13

lemma recovered_14
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ : MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
      IsLebesgueMeasurableFunction n 0 Ω f := by
  first
  | exact _root_.helperForTheorem_7_3_reverse_zeroCodomain_of_nullMeasurableSet
  | solve | apply _root_.helperForTheorem_7_3_reverse_zeroCodomain_of_nullMeasurableSet <;> assumption

#print axioms recovered_14

lemma recovered_15
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hReverse :
      (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
        IsLebesgueMeasurableFunction n 0 Ω f) :
    MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  first
  | exact _root_.helperForTheorem_7_3_reverse_zeroCodomain_imp_nullMeasurableSet
  | solve | apply _root_.helperForTheorem_7_3_reverse_zeroCodomain_imp_nullMeasurableSet <;> assumption

#print axioms recovered_15

lemma recovered_16
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    ¬ IsLebesgueMeasurableFunction n 0 Ω f := by
  first
  | exact _root_.helperForTheorem_7_3_not_measurable_zeroCod_of_not_null
  | solve | apply _root_.helperForTheorem_7_3_not_measurable_zeroCod_of_not_null <;> assumption

#print axioms recovered_16

lemma recovered_17
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) ∧
      ¬ IsLebesgueMeasurableFunction n 0 Ω f := by
  first
  | exact _root_.helperForTheorem_7_3_coordwise_and_not_measurable_zeroCod_of_not_null
  | solve | apply _root_.helperForTheorem_7_3_coordwise_and_not_measurable_zeroCod_of_not_null <;> assumption

#print axioms recovered_17

lemma recovered_18
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    ¬ ((∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
      IsLebesgueMeasurableFunction n 0 Ω f) := by
  first
  | exact _root_.helperForTheorem_7_3_not_reverse_zeroCodomain_of_not_nullMeasurableSet
  | solve | apply _root_.helperForTheorem_7_3_not_reverse_zeroCodomain_of_not_nullMeasurableSet <;> assumption

#print axioms recovered_18

lemma recovered_19
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    (((∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
      IsLebesgueMeasurableFunction n 0 Ω f) ↔ False) := by
  first
  | exact _root_.helperForTheorem_7_3_reverse_zeroCod_iff_false_of_not_null
  | solve | apply _root_.helperForTheorem_7_3_reverse_zeroCod_iff_false_of_not_null <;> assumption

#print axioms recovered_19

lemma recovered_20
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    (hcoord :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j))
    (hReverse :
      (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
        IsLebesgueMeasurableFunction n 0 Ω f) :
    False := by
  first
  | exact _root_.helperForTheorem_7_3_false_of_reverse_zeroCod_and_not_null
  | solve | apply _root_.helperForTheorem_7_3_false_of_reverse_zeroCod_and_not_null <;> assumption

#print axioms recovered_20

lemma recovered_21
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    ((∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
      IsLebesgueMeasurableFunction n 0 Ω f) ↔
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  first
  | exact _root_.helperForTheorem_7_3_reverse_zeroCodomain_iff_nullMeasurableSet
  | solve | apply _root_.helperForTheorem_7_3_reverse_zeroCodomain_iff_nullMeasurableSet <;> assumption

#print axioms recovered_21

lemma recovered_22
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hcoord :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) :
    (IsLebesgueMeasurableFunction n 0 Ω f ↔
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) := by
  first
  | exact _root_.helperForTheorem_7_3_goal_zeroCod_iff_nullMeasurable_of_coordHyp
  | solve | apply _root_.helperForTheorem_7_3_goal_zeroCod_iff_nullMeasurable_of_coordHyp <;> assumption

#print axioms recovered_22

lemma recovered_23
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    ¬ ((∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) := by
  first
  | exact _root_.helperForTheorem_7_3_not_nullMeasurable_not_deriv_from_zeroCod_coords
  | solve | apply _root_.helperForTheorem_7_3_not_nullMeasurable_not_deriv_from_zeroCod_coords <;> assumption

#print axioms recovered_23

lemma recovered_24
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    (IsLebesgueMeasurableFunction n 0 Ω f ↔
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) ↔
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  first
  | exact _root_.helperForTheorem_7_3_target_zeroCodomain_iff_nullMeasurableSet
  | solve | apply _root_.helperForTheorem_7_3_target_zeroCodomain_iff_nullMeasurableSet <;> assumption

#print axioms recovered_24

lemma recovered_25
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    ¬ (IsLebesgueMeasurableFunction n 0 Ω f ↔
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) := by
  first
  | exact _root_.helperForTheorem_7_3_target_zeroCod_not_iff_of_not_null
  | solve | apply _root_.helperForTheorem_7_3_target_zeroCod_not_iff_of_not_null <;> assumption

#print axioms recovered_25

lemma recovered_26
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    (¬ (IsLebesgueMeasurableFunction n 0 Ω f ↔
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j))) ↔
      ¬ MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  first
  | exact _root_.helperForTheorem_7_3_not_target_zeroCodomain_iff_not_nullMeasurableSet
  | solve | apply _root_.helperForTheorem_7_3_not_target_zeroCodomain_iff_not_nullMeasurableSet <;> assumption

#print axioms recovered_26

lemma recovered_27
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    ∃ f : Ω → EuclideanSpace ℝ (Fin 0),
      ¬ (IsLebesgueMeasurableFunction n 0 Ω f ↔
        ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) := by
  first
  | exact _root_.helperForTheorem_7_3_exists_counterexample_zeroCod_of_not_null
  | solve | apply _root_.helperForTheorem_7_3_exists_counterexample_zeroCod_of_not_null <;> assumption

#print axioms recovered_27

lemma recovered_28
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    ∃ f : Ω → EuclideanSpace ℝ (Fin 0),
      (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) ∧
        ¬ IsLebesgueMeasurableFunction n 0 Ω f := by
  first
  | exact _root_.helperForTheorem_7_3_exists_coordwise_not_meas_zeroCod_of_not_null
  | solve | apply _root_.helperForTheorem_7_3_exists_coordwise_not_meas_zeroCod_of_not_null <;> assumption

#print axioms recovered_28

lemma recovered_29
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hIff : IsLebesgueMeasurableFunction n 0 Ω f ↔
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) :
    MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  first
  | exact _root_.helperForTheorem_7_3_nullMeasurableSet_of_target_zeroCodomain_iff
  | solve | apply _root_.helperForTheorem_7_3_nullMeasurableSet_of_target_zeroCodomain_iff <;> assumption

#print axioms recovered_29

lemma recovered_30
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hcoord :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j))
    (hReverse :
      (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
        IsLebesgueMeasurableFunction n 0 Ω f) :
    MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  first
  | exact _root_.helperForTheorem_7_3_nullMeasurable_of_coordHyp_and_reverse_zeroCod
  | solve | apply _root_.helperForTheorem_7_3_nullMeasurable_of_coordHyp_and_reverse_zeroCod <;> assumption

#print axioms recovered_30

lemma recovered_31
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    (hcoord :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j))
    (hReverse :
      (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
        IsLebesgueMeasurableFunction n 0 Ω f) :
    False := by
  first
  | exact _root_.helperForTheorem_7_3_false_of_not_null_and_coordHyp_and_reverse_zeroCod
  | solve | apply _root_.helperForTheorem_7_3_false_of_not_null_and_coordHyp_and_reverse_zeroCod <;> assumption

#print axioms recovered_31

lemma recovered_32
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hcoord :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j))
    (hΩ :
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    IsLebesgueMeasurableFunction n 0 Ω f := by
  first
  | exact _root_.helperForTheorem_7_3_measurable_zeroCod_of_coordHyp_and_nullMeas
  | solve | apply _root_.helperForTheorem_7_3_measurable_zeroCod_of_coordHyp_and_nullMeas <;> assumption

#print axioms recovered_32

lemma recovered_33
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hcoord :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j))
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    ¬ IsLebesgueMeasurableFunction n 0 Ω f := by
  first
  | exact _root_.helperForTheorem_7_3_not_measurable_zeroCod_of_coordHyp_and_not_null
  | solve | apply _root_.helperForTheorem_7_3_not_measurable_zeroCod_of_coordHyp_and_not_null <;> assumption

#print axioms recovered_33

lemma recovered_34
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hcoord :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) :
    (MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) ↔
      ((∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
        IsLebesgueMeasurableFunction n 0 Ω f) := by
  first
  | exact _root_.helperForTheorem_7_3_nullMeasurable_of_coords_zeroCod
  | solve | apply _root_.helperForTheorem_7_3_nullMeasurable_of_coords_zeroCod <;> assumption

#print axioms recovered_34

lemma recovered_35
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hcoord :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) :
    IsLebesgueMeasurableFunction n 0 Ω f ↔
      ((∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
        MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) := by
  first
  | exact _root_.helperForTheorem_7_3_reverse_goal_zeroCod_iff_nullMeas_from_coordHyp
  | solve | apply _root_.helperForTheorem_7_3_reverse_goal_zeroCod_iff_nullMeas_from_coordHyp <;> assumption

#print axioms recovered_35

lemma recovered_36
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    ((∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) ↔
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  first
  | exact _root_.helperForTheorem_7_3_reverseSubgoal_zeroCodomain_iff_nullMeasurableSet
  | solve | apply _root_.helperForTheorem_7_3_reverseSubgoal_zeroCodomain_iff_nullMeasurableSet <;> assumption

#print axioms recovered_36

lemma recovered_37
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hReverseSubgoal :
      (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
        MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  first
  | exact _root_.helperForTheorem_7_3_nullMeasurableSet_of_reverseSubgoal_zeroCodomain
  | solve | apply _root_.helperForTheorem_7_3_nullMeasurableSet_of_reverseSubgoal_zeroCodomain <;> assumption

#print axioms recovered_37

lemma recovered_38
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (hΩ : MeasurableSet Ω) :
    IsLebesgueMeasurableFunction n m Ω f ↔
      ∀ j : Fin m,
        IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j) := by
  first
  | exact _root_.helperForTheorem_7_3_iff_coordinateFunctions_of_measurableSet
  | solve | apply _root_.helperForTheorem_7_3_iff_coordinateFunctions_of_measurableSet <;> assumption

#print axioms recovered_38

theorem recovered_39
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)} (hm : 0 < m) :
    IsLebesgueMeasurableFunction n m Ω f ↔
      ∀ j : Fin m,
        IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j) := by
  first
  | exact _root_.isLebesgueMeasurableFunction_iff_coordinateFunctions
  | solve | apply _root_.isLebesgueMeasurableFunction_iff_coordinateFunctions <;> assumption

#print axioms recovered_39

lemma recovered_40
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hf : IsLebesgueMeasurableScalarFunction n Ω f) :
    IsLebesgueMeasurableScalarFunction n Ω (fun x => φ (f x)) := by
  first
  | exact _root_.helperForTheorem_7_4_comp_continuous_scalar
  | solve | apply _root_.helperForTheorem_7_4_comp_continuous_scalar <;> assumption

#print axioms recovered_40

lemma recovered_41
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → ℝ}
    (hf : IsLebesgueMeasurableScalarFunction n Ω f) :
    IsLebesgueMeasurableScalarFunction n Ω (fun x => |f x|) := by
  first
  | exact _root_.helperForTheorem_7_4_abs_measurable
  | solve | apply _root_.helperForTheorem_7_4_abs_measurable <;> assumption

#print axioms recovered_41

lemma recovered_42
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → ℝ}
    (hf : IsLebesgueMeasurableScalarFunction n Ω f) :
    IsLebesgueMeasurableScalarFunction n Ω (fun x => max (f x) 0) ∧
      IsLebesgueMeasurableScalarFunction n Ω (fun x => min (f x) 0) := by
  first
  | exact _root_.helperForTheorem_7_4_max_min_zero_measurable
  | solve | apply _root_.helperForTheorem_7_4_max_min_zero_measurable <;> assumption

#print axioms recovered_42

theorem recovered_43
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → ℝ}
    (hf : IsLebesgueMeasurableScalarFunction n Ω f) :
    IsLebesgueMeasurableScalarFunction n Ω (fun x => |f x|) ∧
      IsLebesgueMeasurableScalarFunction n Ω (fun x => max (f x) 0) ∧
      IsLebesgueMeasurableScalarFunction n Ω (fun x => min (f x) 0) := by
  first
  | exact _root_.isLebesgueMeasurableScalarFunction_abs_max_min_zero
  | solve | apply _root_.isLebesgueMeasurableScalarFunction_abs_max_min_zero <;> assumption

#print axioms recovered_43

lemma recovered_44
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : Ω → ℝ}
    (hu : IsLebesgueMeasurableScalarFunction n Ω u)
    (hv : IsLebesgueMeasurableScalarFunction n Ω v) :
    IsLebesgueMeasurableFunction n 2 Ω (fun x => !₂[u x, v x]) := by
  first
  | exact _root_.helperForTheorem_7_5_pair_isLebesgueMeasurableFunction
  | solve | apply _root_.helperForTheorem_7_5_pair_isLebesgueMeasurableFunction <;> assumption

#print axioms recovered_44

lemma recovered_45
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : Ω → EuclideanSpace ℝ (Fin m)}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hF : IsLebesgueMeasurableFunction n m Ω F)
    (hφ : Continuous φ) :
    IsLebesgueMeasurableScalarFunction n Ω (fun x => φ (F x)) := by
  first
  | exact _root_.helperForTheorem_7_5_comp_continuous_scalar_of_vector
  | solve | apply _root_.helperForTheorem_7_5_comp_continuous_scalar_of_vector <;> assumption

#print axioms recovered_45

lemma recovered_46
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : Ω → ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsLebesgueMeasurableScalarFunction n Ω u)
    (hv : IsLebesgueMeasurableScalarFunction n Ω v)
    (hψ : Continuous ψ) :
    IsLebesgueMeasurableScalarFunction n Ω (fun x => ψ (!₂[u x, v x])) := by
  first
  | exact _root_.helperForTheorem_7_5_binaryContinuous_measurable
  | solve | apply _root_.helperForTheorem_7_5_binaryContinuous_measurable <;> assumption

#print axioms recovered_46

lemma recovered_47
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : Ω → ℝ} {W : Set ℝ} {φ : W → ℝ}
    (hu : IsLebesgueMeasurableScalarFunction n Ω u)
    (_hW : IsOpen W)
    (huW : ∀ x : Ω, u x ∈ W)
    (hφ : Continuous φ) :
    IsLebesgueMeasurableScalarFunction n Ω (fun x => φ ⟨u x, huW x⟩) := by
  first
  | exact _root_.helperForTheorem_7_5_comp_continuous_scalar_on_openSubtype
  | solve | apply _root_.helperForTheorem_7_5_comp_continuous_scalar_on_openSubtype <;> assumption

#print axioms recovered_47

theorem recovered_48
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f g : Ω → ℝ}
    (hf : IsLebesgueMeasurableScalarFunction n Ω f)
    (hg : IsLebesgueMeasurableScalarFunction n Ω g) :
    IsLebesgueMeasurableScalarFunction n Ω (fun x => f x + g x) ∧
      IsLebesgueMeasurableScalarFunction n Ω (fun x => f x - g x) ∧
    IsLebesgueMeasurableScalarFunction n Ω (fun x => f x * g x) ∧
      IsLebesgueMeasurableScalarFunction n Ω (fun x => max (f x) (g x)) ∧
      IsLebesgueMeasurableScalarFunction n Ω (fun x => min (f x) (g x)) ∧
      ((∀ x : Ω, g x ≠ 0) →
        IsLebesgueMeasurableScalarFunction n Ω (fun x => f x / g x)) := by
  first
  | exact _root_.isLebesgueMeasurableScalarFunction_add_sub_mul_max_min_div
  | solve | apply _root_.isLebesgueMeasurableScalarFunction_add_sub_mul_max_min_div <;> assumption

#print axioms recovered_48
end Section05
end Chap07



end Recovery_F_de94ebe94e9b49c063f55cc1
