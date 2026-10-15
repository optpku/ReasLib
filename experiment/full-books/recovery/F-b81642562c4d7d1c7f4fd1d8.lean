import Lean
import Mathlib
import Analysis2_Tao_2022.Chap07.section04
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b81642562c4d7d1c7f4fd1d8



section Chap07
section Section04

/-  Definition 7.5 (Lebesgue measurability): a set `E ⊆ ℝ^n` is Lebesgue measurable iff
for every set `A ⊆ ℝ^n`, one has
`m*(A) = m*(A ∩ E) + m*(A \ E)`, where `m*` is Lebesgue outer measure. -/

def recovered_0 (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (MeasureTheory.volume.toOuterMeasure).IsCaratheodory E

/-  The Lebesgue measure `m(E)` as a function defined on Lebesgue measurable sets. -/

example : @recovered_0 = @_root_.isLebesgueMeasurable := rfl
#print axioms recovered_0

noncomputable def recovered_1 (n : ℕ) :
    {E : Set (EuclideanSpace ℝ (Fin n)) // isLebesgueMeasurable n E} → ENNReal :=
  fun E => (MeasureTheory.volume.toOuterMeasure) E.1

/-  The index of the last coordinate in `Fin n` when `n ≥ 1`. -/

example : @recovered_1 = @_root_.lebesgueMeasureOfSet := rfl
#print axioms recovered_1

lemma recovered_2 (n : ℕ) (hn : 1 ≤ n) : n - 1 < n := by
  exact Nat.sub_one_lt (by omega : n ≠ 0)

#print axioms recovered_2
abbrev lastCoordinateIndex_lt := @recovered_2

def recovered_3 (n : ℕ) (hn : 1 ≤ n) : Fin n :=
  ⟨n - 1, lastCoordinateIndex_lt n hn⟩

/-  Helper for Lemma 7.2: continuity of the last-coordinate projection on `ℝ^n`. -/

example : @recovered_3 = @_root_.lastCoordinateIndex := rfl
#print axioms recovered_3

lemma recovered_4 (n : ℕ) (hn : 1 ≤ n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => x (lastCoordinateIndex n hn)) := by
  first
  | exact _root_.helperForLemma_7_2_lastCoordinateProjectionContinuous
  | solve | apply _root_.helperForLemma_7_2_lastCoordinateProjectionContinuous <;> assumption

#print axioms recovered_4

lemma recovered_5 (n : ℕ) (hn : 1 ≤ n) :
    IsOpen ({x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoordinateIndex n hn)} :
      Set (EuclideanSpace ℝ (Fin n))) := by
  first
  | exact _root_.helperForLemma_7_2_halfSpaceIsOpen
  | solve | apply _root_.helperForLemma_7_2_halfSpaceIsOpen <;> assumption

#print axioms recovered_5

lemma recovered_6 (n : ℕ)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E) : isLebesgueMeasurable n E := by
  first
  | exact _root_.helperForLemma_7_2_isLebesgueMeasurable_of_isOpen
  | solve | apply _root_.helperForLemma_7_2_isLebesgueMeasurable_of_isOpen <;> assumption

#print axioms recovered_6

lemma recovered_7 (n : ℕ) (hn : 1 ≤ n) :
    isLebesgueMeasurable n
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoordinateIndex n hn)} := by
  first
  | exact _root_.halfSpace_isLebesgueMeasurable
  | solve | apply _root_.halfSpace_isLebesgueMeasurable <;> assumption

#print axioms recovered_7

lemma recovered_8 (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n))) :
    (fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹'
      ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E) = E := by
  first
  | exact _root_.helperForLemma_7_3_preimage_add_image
  | solve | apply _root_.helperForLemma_7_3_preimage_add_image <;> assumption

#print axioms recovered_8

lemma recovered_9 (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (E t : Set (EuclideanSpace ℝ (Fin n))) :
    (fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹'
      (t ∩ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E)) =
        ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) ∩ E := by
  first
  | exact _root_.helperForLemma_7_3_preimage_add_inter
  | solve | apply _root_.helperForLemma_7_3_preimage_add_inter <;> assumption

#print axioms recovered_9

lemma recovered_10 (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (E t : Set (EuclideanSpace ℝ (Fin n))) :
    (fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹'
      (t \ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E)) =
        ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) \ E := by
  first
  | exact _root_.helperForLemma_7_3_preimage_add_diff
  | solve | apply _root_.helperForLemma_7_3_preimage_add_diff <;> assumption

#print axioms recovered_10

lemma recovered_11
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (hE : isLebesgueMeasurable n E) :
    isLebesgueMeasurable n ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E) ∧
      MeasureTheory.volume ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E) =
        MeasureTheory.volume E := by
  first
  | exact _root_.helperForLemma_7_3_translation_preserves_measurability_and_volume
  | solve | apply _root_.helperForLemma_7_3_translation_preserves_measurability_and_volume <;> assumption

#print axioms recovered_11

lemma recovered_12 (n N : ℕ)
    (E : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hE : ∀ j : Fin N, isLebesgueMeasurable n (E j)) :
    isLebesgueMeasurable n (⋃ j, E j) ∧ isLebesgueMeasurable n (⋂ j, E j) := by
  first
  | exact _root_.helperForLemma_7_3_finite_union_and_intersection
  | solve | apply _root_.helperForLemma_7_3_finite_union_and_intersection <;> assumption

#print axioms recovered_12

lemma recovered_13 (n : ℕ) (i : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => x i) := by
  first
  | exact _root_.helperForLemma_7_3_coordinateProjectionContinuous
  | solve | apply _root_.helperForLemma_7_3_coordinateProjectionContinuous <;> assumption

#print axioms recovered_13

lemma recovered_14 (n : ℕ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    isLebesgueMeasurable n {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a i < x i ∧ x i < b i} ∧
      isLebesgueMeasurable n
        {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a i ≤ x i ∧ x i ≤ b i} := by
  first
  | exact _root_.helperForLemma_7_3_coordinate_open_closed_boxes_measurable
  | solve | apply _root_.helperForLemma_7_3_coordinate_open_closed_boxes_measurable <;> assumption

#print axioms recovered_14

lemma recovered_15 (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (hE0 : (MeasureTheory.volume.toOuterMeasure) E = 0) :
    isLebesgueMeasurable n E := by
  first
  | exact _root_.helperForLemma_7_3_outerMeasure_zero_implies_measurable
  | solve | apply _root_.helperForLemma_7_3_outerMeasure_zero_implies_measurable <;> assumption

#print axioms recovered_15

theorem recovered_16 (n : ℕ) :
    (∀ E : Set (EuclideanSpace ℝ (Fin n)),
      isLebesgueMeasurable n E → isLebesgueMeasurable n Eᶜ) ∧
    (∀ (E : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)),
      isLebesgueMeasurable n E →
        isLebesgueMeasurable n ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E) ∧
          MeasureTheory.volume ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E) =
            MeasureTheory.volume E) ∧
    (∀ E₁ E₂ : Set (EuclideanSpace ℝ (Fin n)),
      isLebesgueMeasurable n E₁ →
        isLebesgueMeasurable n E₂ →
          isLebesgueMeasurable n (E₁ ∩ E₂) ∧ isLebesgueMeasurable n (E₁ ∪ E₂)) ∧
    (∀ (N : ℕ) (E : Fin N → Set (EuclideanSpace ℝ (Fin n))),
      (∀ j : Fin N, isLebesgueMeasurable n (E j)) →
        isLebesgueMeasurable n (⋃ j, E j) ∧ isLebesgueMeasurable n (⋂ j, E j)) ∧
    (∀ a b : EuclideanSpace ℝ (Fin n),
      isLebesgueMeasurable n {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a i < x i ∧ x i < b i} ∧
        isLebesgueMeasurable n
          {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a i ≤ x i ∧ x i ≤ b i}) ∧
    (∀ E : Set (EuclideanSpace ℝ (Fin n)),
      (MeasureTheory.volume.toOuterMeasure) E = 0 → isLebesgueMeasurable n E) := by
  first
  | exact _root_.measurableSet_properties
  | solve | apply _root_.measurableSet_properties <;> assumption

#print axioms recovered_16

noncomputable def recovered_17 {α : Type*}
    (mStar : MeasureTheory.OuterMeasure α) : @MeasureTheory.Measure α mStar.caratheodory :=
  @MeasureTheory.OuterMeasure.toMeasure α mStar.caratheodory mStar (le_rfl)

/-  Helper for Lemma 7.4: one member of a pairwise disjoint family is disjoint from the finite
union of all other members indexed by a `Finset` that does not contain it. -/

example : @recovered_17 = @_root_.outerMeasureRestrictedMeasure := rfl
#print axioms recovered_17

lemma recovered_18 {α J : Type*}
    (E : J → Set α) (hDisj : Pairwise (fun i j => Disjoint (E i) (E j)))
    (s : Finset J) (i : J) (hi : i ∉ s) :
    Disjoint (E i) (⋃ j ∈ (s : Set J), E j) := by
  first
  | exact _root_.helperForLemma_7_4_disjoint_with_biUnion_of_finset
  | solve | apply _root_.helperForLemma_7_4_disjoint_with_biUnion_of_finset <;> assumption

#print axioms recovered_18

lemma recovered_19 {α J : Type*}
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) (A : Set α)
    (s : Finset J) :
    mStar (A ∩ ⋃ j ∈ (s : Set J), E j) = Finset.sum s (fun j => mStar (A ∩ E j)) := by
  first
  | exact _root_.helperForLemma_7_4_outerMeasure_inter_biUnion_finset_eq_sum
  | solve | apply _root_.helperForLemma_7_4_outerMeasure_inter_biUnion_finset_eq_sum <;> assumption

#print axioms recovered_19

lemma recovered_20 {α J : Type*} [Fintype J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) :
    outerMeasureRestrictedMeasure mStar (⋃ j, E j) =
      ∑ j, outerMeasureRestrictedMeasure mStar (E j) := by
  first
  | exact _root_.helperForLemma_7_4_restricted_measure_biUnion_univ_eq_sum
  | solve | apply _root_.helperForLemma_7_4_restricted_measure_biUnion_univ_eq_sum <;> assumption

#print axioms recovered_20

theorem recovered_21 {α J : Type*} [Fintype J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) (A : Set α) :
    mStar (A ∩ ⋃ j, E j) = ∑ j, mStar (A ∩ E j) ∧
      outerMeasureRestrictedMeasure mStar (⋃ j, E j) =
        ∑ j, outerMeasureRestrictedMeasure mStar (E j) := by
  first
  | exact _root_.outerMeasure_finite_additivity
  | solve | apply _root_.outerMeasure_finite_additivity <;> assumption

#print axioms recovered_21

theorem recovered_22 {α : Type*} [MeasurableSpace α]
    (m : MeasureTheory.Measure α) (A B : Set α) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) :
    MeasurableSet (B \ A) ∧ m (B \ A) + m A = m B := by
  first
  | exact _root_.measurableSet_diff_and_measure_add_eq_of_subset
  | solve | apply _root_.measurableSet_diff_and_measure_add_eq_of_subset <;> assumption

#print axioms recovered_22

lemma recovered_23 {α J : Type*} [Countable J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j)) :
    mStar.IsCaratheodory (⋃ j, E j) := by
  first
  | exact _root_.helperForLemma_7_5_iUnion_isCaratheodory
  | solve | apply _root_.helperForLemma_7_5_iUnion_isCaratheodory <;> assumption

#print axioms recovered_23

lemma recovered_24 {α J : Type*}
    (E : J → Set α) (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) :
    Pairwise (Function.onFun Disjoint E) := by
  first
  | exact _root_.helperForLemma_7_5_pairwise_disjoint_on
  | solve | apply _root_.helperForLemma_7_5_pairwise_disjoint_on <;> assumption

#print axioms recovered_24

lemma recovered_25 {α J : Type*} [Countable J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) :
    outerMeasureRestrictedMeasure mStar (⋃ j, E j) =
      ∑' j, outerMeasureRestrictedMeasure mStar (E j) := by
  first
  | exact _root_.helperForLemma_7_5_restrictedMeasure_iUnion_eq_tsum
  | solve | apply _root_.helperForLemma_7_5_restrictedMeasure_iUnion_eq_tsum <;> assumption

#print axioms recovered_25

theorem recovered_26 {α J : Type*} [Countable J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) :
    mStar.IsCaratheodory (⋃ j, E j) ∧
      outerMeasureRestrictedMeasure mStar (⋃ j, E j) =
        ∑' j, outerMeasureRestrictedMeasure mStar (E j) := by
  first
  | exact _root_.outerMeasure_countable_additivity
  | solve | apply _root_.outerMeasure_countable_additivity <;> assumption

#print axioms recovered_26

lemma recovered_27 {α J : Type*} [Countable J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) :
    mStar.IsCaratheodory (⋃ j, E j) ∧
      outerMeasureRestrictedMeasure mStar (⋃ j, E j) =
        ∑' j, outerMeasureRestrictedMeasure mStar (E j) := by
  first
  | exact _root_.outerMeasure_countable_disjoint_union_measurable
  | solve | apply _root_.outerMeasure_countable_disjoint_union_measurable <;> assumption

#print axioms recovered_27

theorem recovered_28 {α J : Type*} [MeasurableSpace α] [Countable J]
    (Ω : J → Set α) (hΩ : ∀ j : J, MeasurableSet (Ω j)) :
    MeasurableSet (⋃ j, Ω j) ∧ MeasurableSet (⋂ j, Ω j) := by
  first
  | exact _root_.measurableSet_iUnion_iInter_of_countable
  | solve | apply _root_.measurableSet_iUnion_iInter_of_countable <;> assumption

#print axioms recovered_28

lemma recovered_29 (n : ℕ) (a b : Fin n → ℝ) :
    IsOpen {x : Fin n → ℝ | ∀ i : Fin n, a i < x i ∧ x i < b i} := by
  first
  | exact _root_.helperForLemma_7_8_coordinateOpenBox_isOpen_fun
  | solve | apply _root_.helperForLemma_7_8_coordinateOpenBox_isOpen_fun <;> assumption

#print axioms recovered_29

lemma recovered_30 (n : ℕ)
    (E : Set (Fin n → ℝ)) (hE : IsOpen E) {x : Fin n → ℝ} (hx : x ∈ E) :
    ∃ a b : Fin n → ℝ,
      x ∈ {y : Fin n → ℝ | ∀ i : Fin n, a i < y i ∧ y i < b i} ∧
      {y : Fin n → ℝ | ∀ i : Fin n, a i < y i ∧ y i < b i} ⊆ E := by
  first
  | exact _root_.helperForLemma_7_8_exists_coordinateOpenBox_subset_of_mem_fun
  | solve | apply _root_.helperForLemma_7_8_exists_coordinateOpenBox_subset_of_mem_fun <;> assumption

#print axioms recovered_30

lemma recovered_31 (n : ℕ)
    (E : Set (Fin n → ℝ)) (hE : IsOpen E) :
    let I0 := {ab : (Fin n → ℝ) × (Fin n → ℝ) |
      {x : Fin n → ℝ | ∀ i : Fin n, ab.1 i < x i ∧ x i < ab.2 i} ⊆ E}
    E = ⋃ k : I0, {x : Fin n → ℝ | ∀ i : Fin n, k.1.1 i < x i ∧ x i < k.1.2 i} := by
  first
  | exact _root_.helperForLemma_7_8_eq_iUnion_all_boxes_subset_fun
  | solve | apply _root_.helperForLemma_7_8_eq_iUnion_all_boxes_subset_fun <;> assumption

#print axioms recovered_31

lemma recovered_32 (n : ℕ)
    (E : Set (Fin n → ℝ)) (hE : IsOpen E) :
    ∃ T : Set {ab : (Fin n → ℝ) × (Fin n → ℝ) |
          {x : Fin n → ℝ | ∀ i : Fin n, ab.1 i < x i ∧ x i < ab.2 i} ⊆ E},
      T.Countable ∧
      E = ⋃ k ∈ T, {x : Fin n → ℝ | ∀ i : Fin n, k.1.1 i < x i ∧ x i < k.1.2 i} := by
  first
  | exact _root_.helperForLemma_7_8_countable_subcover_of_all_boxes_fun
  | solve | apply _root_.helperForLemma_7_8_countable_subcover_of_all_boxes_fun <;> assumption

#print axioms recovered_32

lemma recovered_33 (n : ℕ)
    (E : Set (Fin n → ℝ)) (hE : IsOpen E) :
    ∃ (I : Type) (_hI : Countable I) (a b : I → Fin n → ℝ),
      E = ⋃ k : I, {x : Fin n → ℝ | ∀ i : Fin n, a k i < x i ∧ x i < b k i} := by
  first
  | exact _root_.helperForLemma_7_8_isOpen_eq_iUnion_countable_coordinateOpenBoxes_fun
  | solve | apply _root_.helperForLemma_7_8_isOpen_eq_iUnion_countable_coordinateOpenBoxes_fun <;> assumption

#print axioms recovered_33

theorem recovered_34 (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : IsOpen E) :
    ∃ (I : Type) (_hI : Countable I) (a b : I → Fin n → ℝ),
      E = ⋃ k : I, {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a k i < x i ∧ x i < b k i} := by
  first
  | exact _root_.isOpen_eq_iUnion_countable_coordinateOpenBoxes
  | solve | apply _root_.isOpen_eq_iUnion_countable_coordinateOpenBoxes <;> assumption

#print axioms recovered_34

lemma recovered_35 (n : ℕ) :
    (∀ E : Set (EuclideanSpace ℝ (Fin n)), IsOpen E → isLebesgueMeasurable n E) ∧
      (∀ E : Set (EuclideanSpace ℝ (Fin n)), IsClosed E → isLebesgueMeasurable n E) := by
  first
  | exact _root_.isLebesgueMeasurable_of_isOpen_or_isClosed
  | solve | apply _root_.isLebesgueMeasurable_of_isOpen_or_isClosed <;> assumption

#print axioms recovered_35

theorem recovered_36 (n : ℕ)
    (A B : Set (EuclideanSpace ℝ (Fin n))) (hAB : A ⊆ B)
    (hBzero : MeasureTheory.volume B = 0) :
    isLebesgueMeasurable n A ∧ MeasureTheory.volume A = 0 := by
  first
  | exact _root_.isLebesgueMeasurable_and_volume_eq_zero_of_subset_of_volume_eq_zero
  | solve | apply _root_.isLebesgueMeasurable_and_volume_eq_zero_of_subset_of_volume_eq_zero <;> assumption

#print axioms recovered_36

lemma recovered_37 :
    let Qfun : Set (Fin 2 → ℝ) :=
      Set.univ.pi (fun _ : Fin 2 => Set.range (fun q : ℚ => (q : ℝ)))
    Qfun.Countable ∧ Dense Qfun := by
  first
  | exact _root_.helperForProposition_7_16_rationalFunctionSet_countable_dense
  | solve | apply _root_.helperForProposition_7_16_rationalFunctionSet_countable_dense <;> assumption

#print axioms recovered_37

lemma recovered_38 :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | ∀ i : Fin 2, x i ∈ Set.range (fun q : ℚ => (q : ℝ))}
    Q.Countable ∧ Dense Q ∧ MeasureTheory.volume Q = 0 ∧ isLebesgueMeasurable 2 Q := by
  first
  | exact _root_.helperForProposition_7_16_rationalGrid_countable_dense_zero_measurable
  | solve | apply _root_.helperForProposition_7_16_rationalGrid_countable_dense_zero_measurable <;> assumption

#print axioms recovered_38

lemma recovered_39 :
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1}
    isLebesgueMeasurable 2 U ∧ MeasureTheory.volume U = 1 := by
  first
  | exact _root_.helperForProposition_7_16_unitSquare_measurable_volume_one
  | solve | apply _root_.helperForProposition_7_16_unitSquare_measurable_volume_one <;> assumption

#print axioms recovered_39

lemma recovered_40
    (A Q : Set (EuclideanSpace ℝ (Fin 2))) (hQDense : Dense Q) (hQSubset : Q ⊆ Aᶜ) :
    interior A = ∅ := by
  first
  | exact _root_.helperForProposition_7_16_emptyInterior_from_dense_complement
  | solve | apply _root_.helperForProposition_7_16_emptyInterior_from_dense_complement <;> assumption

#print axioms recovered_40

theorem recovered_41 :
    let A : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | (∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1)} \
        {x | ∀ i : Fin 2, x i ∈ Set.range (fun q : ℚ => (q : ℝ))}
    isLebesgueMeasurable 2 A ∧ MeasureTheory.volume A = 1 ∧ interior A = ∅ := by
  first
  | exact _root_.unitSquare_diff_rationalPoints
  | solve | apply _root_.unitSquare_diff_rationalPoints <;> assumption

#print axioms recovered_41
end Section04
end Chap07



end Recovery_F_b81642562c4d7d1c7f4fd1d8
