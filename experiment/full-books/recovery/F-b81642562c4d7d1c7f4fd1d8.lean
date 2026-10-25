import Lean
import Mathlib
import Analysis2_Tao_2022.Chap07.section04
import ReasLib.MeasureTheory.Lebesgue.Euclidean
import ReasLib.MeasureTheory.NullMeasurable
import ReasLib.MeasureTheory.OuterMeasure.Caratheodory
import ReasLib.Topology.CoordinateBox
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b81642562c4d7d1c7f4fd1d8

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



section Chap07
section Section04

                                                                                       
                                
                                                                         

def recovered_0 (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (MeasureTheory.volume.toOuterMeasure).IsCaratheodory E

                                                                                     

example : @recovered_0 = (by first | exact @_root_.isLebesgueMeasurable | (apply _root_.isLebesgueMeasurable <;> assumption) | (intros; apply _root_.isLebesgueMeasurable <;> assumption)) := rfl
#print axioms recovered_0
abbrev isLebesgueMeasurable (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (MeasureTheory.volume.toOuterMeasure).IsCaratheodory E

                                                                                     

noncomputable def recovered_1 (n : ℕ) :
    {E : Set (EuclideanSpace ℝ (Fin n)) // isLebesgueMeasurable n E} → ENNReal :=
  fun E => (MeasureTheory.volume.toOuterMeasure) E.1

                                                                

example : @recovered_1 = (by first | exact @_root_.lebesgueMeasureOfSet | (apply _root_.lebesgueMeasureOfSet <;> assumption) | (intros; apply _root_.lebesgueMeasureOfSet <;> assumption)) := rfl
#print axioms recovered_1
noncomputable abbrev lebesgueMeasureOfSet (n : ℕ) :
    {E : Set (EuclideanSpace ℝ (Fin n)) // isLebesgueMeasurable n E} → ENNReal :=
  fun E => (MeasureTheory.volume.toOuterMeasure) E.1

                                                                

lemma recovered_2 (n : ℕ) (hn : 1 ≤ n) : n - 1 < n := by
  exact Nat.sub_one_lt (by omega : n ≠ 0)

#print axioms recovered_2
alias «lastCoordinateIndex_lt» := recovered_2

def recovered_3 (n : ℕ) (hn : 1 ≤ n) : Fin n :=
  ⟨n - 1, lastCoordinateIndex_lt n hn⟩

                                                                                   

example : @recovered_3 = (by first | exact @_root_.lastCoordinateIndex | (apply _root_.lastCoordinateIndex <;> assumption) | (intros; apply _root_.lastCoordinateIndex <;> assumption)) := rfl
#print axioms recovered_3
abbrev lastCoordinateIndex (n : ℕ) (hn : 1 ≤ n) : Fin n :=
  ⟨n - 1, lastCoordinateIndex_lt n hn⟩

                                                                                   

lemma recovered_4 (n : ℕ) (hn : 1 ≤ n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => x (lastCoordinateIndex n hn)) := by
  first
  | exact _root_.PiLp.continuous_apply
  | exact _root_.PiLp.continuous_apply (n := n) (hn := hn)
  | solve | apply _root_.PiLp.continuous_apply <;> assumption
  | solve | symm; apply _root_.PiLp.continuous_apply <;> assumption

#print axioms recovered_4
alias «helperForLemma_7_2_lastCoordinateProjectionContinuous» := recovered_4

lemma recovered_5 (n : ℕ) (hn : 1 ≤ n) :
    IsOpen ({x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoordinateIndex n hn)} :
      Set (EuclideanSpace ℝ (Fin n))) := by
  simpa [Set.preimage] using
    (isOpen_Ioi.preimage (helperForLemma_7_2_lastCoordinateProjectionContinuous n hn))
#print axioms recovered_5
alias «helperForLemma_7_2_halfSpaceIsOpen» := recovered_5

lemma recovered_6 (n : ℕ)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E) : isLebesgueMeasurable n E := by
  unfold isLebesgueMeasurable
  exact (MeasureTheory.le_toOuterMeasure_caratheodory MeasureTheory.volume) E hE.measurableSet
#print axioms recovered_6
alias «helperForLemma_7_2_isLebesgueMeasurable_of_isOpen» := recovered_6

lemma recovered_7 (n : ℕ) (hn : 1 ≤ n) :
    isLebesgueMeasurable n
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoordinateIndex n hn)} := by
  exact helperForLemma_7_2_isLebesgueMeasurable_of_isOpen n
    (helperForLemma_7_2_halfSpaceIsOpen n hn)
#print axioms recovered_7
alias «halfSpace_isLebesgueMeasurable» := recovered_7

lemma recovered_8 (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n))) :
    (fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹'
      ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E) = E := by
  ext y
  constructor
  · intro hy
    rcases hy with ⟨z, hz, hzEq⟩
    have hyz : y = z := (add_left_cancel (a := x) hzEq).symm
    exact hyz ▸ hz
  · intro hy
    exact ⟨y, hy, rfl⟩
#print axioms recovered_8
alias «helperForLemma_7_3_preimage_add_image» := recovered_8

lemma recovered_9 (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (E t : Set (EuclideanSpace ℝ (Fin n))) :
    (fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹'
      (t ∩ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E)) =
        ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) ∩ E := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.MeasureTheory.Lebesgue.Euclidean.0.MeasureTheory.Lebesgue.preimage_add_inter_image")
  | exact (recoveryPrivate% "_private.ReasLib.MeasureTheory.Lebesgue.Euclidean.0.MeasureTheory.Lebesgue.preimage_add_inter_image") (n := n) (x := x) (E := E) (t := t)
  | solve | apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.Lebesgue.Euclidean.0.MeasureTheory.Lebesgue.preimage_add_inter_image") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.Lebesgue.Euclidean.0.MeasureTheory.Lebesgue.preimage_add_inter_image") <;> assumption

#print axioms recovered_9
alias «helperForLemma_7_3_preimage_add_inter» := recovered_9

lemma recovered_10 (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (E t : Set (EuclideanSpace ℝ (Fin n))) :
    (fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹'
      (t \ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E)) =
        ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) \ E := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.MeasureTheory.Lebesgue.Euclidean.0.MeasureTheory.Lebesgue.preimage_add_diff_image")
  | exact (recoveryPrivate% "_private.ReasLib.MeasureTheory.Lebesgue.Euclidean.0.MeasureTheory.Lebesgue.preimage_add_diff_image") (n := n) (x := x) (E := E) (t := t)
  | solve | apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.Lebesgue.Euclidean.0.MeasureTheory.Lebesgue.preimage_add_diff_image") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.Lebesgue.Euclidean.0.MeasureTheory.Lebesgue.preimage_add_diff_image") <;> assumption

#print axioms recovered_10
alias «helperForLemma_7_3_preimage_add_diff» := recovered_10

lemma recovered_11
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (hE : isLebesgueMeasurable n E) :
    isLebesgueMeasurable n ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E) ∧
      MeasureTheory.volume ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E) =
        MeasureTheory.volume E := by
  first
  | exact _root_.MeasureTheory.Lebesgue.isCaratheodory_image_add_and_volume
  | exact _root_.MeasureTheory.Lebesgue.isCaratheodory_image_add_and_volume (n := n) (E := E) (x := x) (hE := hE)
  | solve | apply _root_.MeasureTheory.Lebesgue.isCaratheodory_image_add_and_volume <;> assumption
  | solve | symm; apply _root_.MeasureTheory.Lebesgue.isCaratheodory_image_add_and_volume <;> assumption

#print axioms recovered_11
alias «helperForLemma_7_3_translation_preserves_measurability_and_volume» := recovered_11

lemma recovered_12 (n N : ℕ)
    (E : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hE : ∀ j : Fin N, isLebesgueMeasurable n (E j)) :
    isLebesgueMeasurable n (⋃ j, E j) ∧ isLebesgueMeasurable n (⋂ j, E j) := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap07.section04.0.helperForLemma_7_3_finite_union_and_intersection")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap07.section04.0.helperForLemma_7_3_finite_union_and_intersection") (n := n) (N := N) (E := E) (hE := hE)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap07.section04.0.helperForLemma_7_3_finite_union_and_intersection") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap07.section04.0.helperForLemma_7_3_finite_union_and_intersection") <;> assumption

#print axioms recovered_12
alias «helperForLemma_7_3_finite_union_and_intersection» := recovered_12

lemma recovered_13 (n : ℕ) (i : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => x i) := by
  first
  | exact _root_.PiLp.continuous_apply
  | exact _root_.PiLp.continuous_apply (n := n) (i := i)
  | solve | apply _root_.PiLp.continuous_apply <;> assumption
  | solve | symm; apply _root_.PiLp.continuous_apply <;> assumption

#print axioms recovered_13
alias «helperForLemma_7_3_coordinateProjectionContinuous» := recovered_13

lemma recovered_14 (n : ℕ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    isLebesgueMeasurable n {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a i < x i ∧ x i < b i} ∧
      isLebesgueMeasurable n
        {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a i ≤ x i ∧ x i ≤ b i} := by
  first
  | exact _root_.MeasureTheory.Lebesgue.isCaratheodory_coordinateBoxes
  | exact _root_.MeasureTheory.Lebesgue.isCaratheodory_coordinateBoxes (n := n) (a := a) (b := b)
  | solve | apply _root_.MeasureTheory.Lebesgue.isCaratheodory_coordinateBoxes <;> assumption
  | solve | symm; apply _root_.MeasureTheory.Lebesgue.isCaratheodory_coordinateBoxes <;> assumption

#print axioms recovered_14
alias «helperForLemma_7_3_coordinate_open_closed_boxes_measurable» := recovered_14

lemma recovered_15 (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (hE0 : (MeasureTheory.volume.toOuterMeasure) E = 0) :
    isLebesgueMeasurable n E := by
  first
  | exact _root_.MeasureTheory.Measure.isCaratheodory_of_measure_eq_zero
  | exact _root_.MeasureTheory.Measure.isCaratheodory_of_measure_eq_zero (n := n) (E := E) (hE0 := hE0)
  | solve | apply _root_.MeasureTheory.Measure.isCaratheodory_of_measure_eq_zero <;> assumption
  | solve | symm; apply _root_.MeasureTheory.Measure.isCaratheodory_of_measure_eq_zero <;> assumption

#print axioms recovered_15
alias «helperForLemma_7_3_outerMeasure_zero_implies_measurable» := recovered_15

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
  | exact _root_.measurableSet_properties (n := n)
  | solve | apply _root_.measurableSet_properties <;> assumption
  | solve | symm; apply _root_.measurableSet_properties <;> assumption

#print axioms recovered_16
alias «measurableSet_properties» := recovered_16

noncomputable def recovered_17 {α : Type*}
    (mStar : MeasureTheory.OuterMeasure α) : @MeasureTheory.Measure α mStar.caratheodory :=
  @MeasureTheory.OuterMeasure.toMeasure α mStar.caratheodory mStar (le_rfl)

                                                                                              
                                                                             

theorem recovered_owner_equation_17 {α : Type*} (mStar : MeasureTheory.OuterMeasure α) : recovered_17 (α := α) (mStar := mStar) = (@_root_.MeasureTheory.OuterMeasure.toMeasure α mStar.caratheodory mStar le_rfl) := by rfl
#print axioms recovered_owner_equation_17
#print axioms recovered_17
noncomputable abbrev outerMeasureRestrictedMeasure {α : Type*}
    (mStar : MeasureTheory.OuterMeasure α) : @MeasureTheory.Measure α mStar.caratheodory :=
  @MeasureTheory.OuterMeasure.toMeasure α mStar.caratheodory mStar (le_rfl)

                                                                                              
                                                                             

lemma recovered_18 {α J : Type*}
    (E : J → Set α) (hDisj : Pairwise (fun i j => Disjoint (E i) (E j)))
    (s : Finset J) (i : J) (hi : i ∉ s) :
    Disjoint (E i) (⋃ j ∈ (s : Set J), E j) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.MeasureTheory.OuterMeasure.Caratheodory.0.MeasureTheory.OuterMeasure.disjoint_biUnion_finset_of_not_mem")
  | exact (recoveryPrivate% "_private.ReasLib.MeasureTheory.OuterMeasure.Caratheodory.0.MeasureTheory.OuterMeasure.disjoint_biUnion_finset_of_not_mem") (α := α) (J := J) (E := E) (hDisj := hDisj) (s := s) (i := i) (hi := hi)
  | solve | apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.OuterMeasure.Caratheodory.0.MeasureTheory.OuterMeasure.disjoint_biUnion_finset_of_not_mem") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.OuterMeasure.Caratheodory.0.MeasureTheory.OuterMeasure.disjoint_biUnion_finset_of_not_mem") <;> assumption

#print axioms recovered_18
alias «helperForLemma_7_4_disjoint_with_biUnion_of_finset» := recovered_18

lemma recovered_19 {α J : Type*}
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) (A : Set α)
    (s : Finset J) :
    mStar (A ∩ ⋃ j ∈ (s : Set J), E j) = Finset.sum s (fun j => mStar (A ∩ E j)) := by
  first
  | exact _root_.MeasureTheory.OuterMeasure.measure_inter_biUnion_finset
  | exact _root_.MeasureTheory.OuterMeasure.measure_inter_biUnion_finset (α := α) (J := J) (mStar := mStar) (E := E) (hMeas := hMeas) (hDisj := hDisj) (A := A) (s := s)
  | solve | apply _root_.MeasureTheory.OuterMeasure.measure_inter_biUnion_finset <;> assumption
  | solve | symm; apply _root_.MeasureTheory.OuterMeasure.measure_inter_biUnion_finset <;> assumption

#print axioms recovered_19
alias «helperForLemma_7_4_outerMeasure_inter_biUnion_finset_eq_sum» := recovered_19

lemma recovered_20 {α J : Type*} [Fintype J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) :
    outerMeasureRestrictedMeasure mStar (⋃ j, E j) =
      ∑ j, outerMeasureRestrictedMeasure mStar (E j) := by
  classical
  let μ : @MeasureTheory.Measure α mStar.caratheodory := outerMeasureRestrictedMeasure mStar
  have hPairwiseDisjoint : Set.PairwiseDisjoint (↑(Finset.univ : Finset J)) E := by
    intro i hi j hj hij
    exact hDisj hij
  have hMeasFinite : ∀ j ∈ (Finset.univ : Finset J), @MeasurableSet α mStar.caratheodory (E j) := by
    intro j hj
    exact hMeas j
  have hBiUnion :
      μ (⋃ j ∈ (Finset.univ : Finset J), E j) =
        ∑ p ∈ (Finset.univ : Finset J), μ (E p) := by
    exact MeasureTheory.measure_biUnion_finset (μ := μ) hPairwiseDisjoint hMeasFinite
  have hUnionEq : (⋃ j ∈ (Finset.univ : Finset J), E j) = ⋃ j, E j := by
    ext x
    simp
  calc
    outerMeasureRestrictedMeasure mStar (⋃ j, E j)
        = μ (⋃ j, E j) := by
          rfl
    _ = μ (⋃ j ∈ (Finset.univ : Finset J), E j) := by
          rw [hUnionEq]
    _ = ∑ p ∈ (Finset.univ : Finset J), μ (E p) := hBiUnion
    _ = ∑ j, μ (E j) := by
          simp
    _ = ∑ j, outerMeasureRestrictedMeasure mStar (E j) := by
          rfl
#print axioms recovered_20
alias «helperForLemma_7_4_restricted_measure_biUnion_univ_eq_sum» := recovered_20

theorem recovered_21 {α J : Type*} [Fintype J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) (A : Set α) :
    mStar (A ∩ ⋃ j, E j) = ∑ j, mStar (A ∩ E j) ∧
      outerMeasureRestrictedMeasure mStar (⋃ j, E j) =
        ∑ j, outerMeasureRestrictedMeasure mStar (E j) := by
  constructor
  · simpa using
      helperForLemma_7_4_outerMeasure_inter_biUnion_finset_eq_sum
        mStar E hMeas hDisj A Finset.univ
  · exact helperForLemma_7_4_restricted_measure_biUnion_univ_eq_sum mStar E hMeas hDisj
#print axioms recovered_21
alias «outerMeasure_finite_additivity» := recovered_21

theorem recovered_22 {α : Type*} [MeasurableSpace α]
    (m : MeasureTheory.Measure α) (A B : Set α) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) :
    MeasurableSet (B \ A) ∧ m (B \ A) + m A = m B := by
  first
  | exact _root_.measurableSet_diff_and_measure_add_eq_of_subset
  | exact _root_.measurableSet_diff_and_measure_add_eq_of_subset (α := α) (m := m) (A := A) (B := B) (hA := hA) (hB := hB) (hAB := hAB)
  | solve | apply _root_.measurableSet_diff_and_measure_add_eq_of_subset <;> assumption
  | solve | symm; apply _root_.measurableSet_diff_and_measure_add_eq_of_subset <;> assumption

#print axioms recovered_22
alias «measurableSet_diff_and_measure_add_eq_of_subset» := recovered_22

lemma recovered_23 {α J : Type*} [Countable J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j)) :
    mStar.IsCaratheodory (⋃ j, E j) := by
  have hMeasurable : ∀ j, @MeasurableSet α mStar.caratheodory (E j) := by
    intro j
    exact hMeas j
  simpa using MeasurableSet.iUnion hMeasurable
#print axioms recovered_23
alias «helperForLemma_7_5_iUnion_isCaratheodory» := recovered_23

lemma recovered_24 {α J : Type*}
    (E : J → Set α) (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) :
    Pairwise (Function.onFun Disjoint E) := by
  simpa [Function.onFun] using hDisj
#print axioms recovered_24
alias «helperForLemma_7_5_pairwise_disjoint_on» := recovered_24

lemma recovered_25 {α J : Type*} [Countable J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) :
    outerMeasureRestrictedMeasure mStar (⋃ j, E j) =
      ∑' j, outerMeasureRestrictedMeasure mStar (E j) := by
  let μ : @MeasureTheory.Measure α mStar.caratheodory := outerMeasureRestrictedMeasure mStar
  have hMeasurable : ∀ j, @MeasurableSet α mStar.caratheodory (E j) := by
    intro j
    exact hMeas j
  have hPairwise : Pairwise (Function.onFun Disjoint E) :=
    helperForLemma_7_5_pairwise_disjoint_on E hDisj
  calc
    outerMeasureRestrictedMeasure mStar (⋃ j, E j)
        = μ (⋃ j, E j) := by
          rfl
    _ = ∑' j, μ (E j) := by
          exact MeasureTheory.measure_iUnion hPairwise hMeasurable
    _ = ∑' j, outerMeasureRestrictedMeasure mStar (E j) := by
          rfl
#print axioms recovered_25
alias «helperForLemma_7_5_restrictedMeasure_iUnion_eq_tsum» := recovered_25

theorem recovered_26 {α J : Type*} [Countable J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) :
    mStar.IsCaratheodory (⋃ j, E j) ∧
      outerMeasureRestrictedMeasure mStar (⋃ j, E j) =
        ∑' j, outerMeasureRestrictedMeasure mStar (E j) := by
  constructor
  · exact helperForLemma_7_5_iUnion_isCaratheodory mStar E hMeas
  · exact helperForLemma_7_5_restrictedMeasure_iUnion_eq_tsum mStar E hMeas hDisj
#print axioms recovered_26
alias «outerMeasure_countable_additivity» := recovered_26

lemma recovered_27 {α J : Type*} [Countable J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) :
    mStar.IsCaratheodory (⋃ j, E j) ∧
      outerMeasureRestrictedMeasure mStar (⋃ j, E j) =
        ∑' j, outerMeasureRestrictedMeasure mStar (E j) := by
  simpa using outerMeasure_countable_additivity mStar E hMeas hDisj
#print axioms recovered_27
alias «outerMeasure_countable_disjoint_union_measurable» := recovered_27

theorem recovered_28 {α J : Type*} [MeasurableSpace α] [Countable J]
    (Ω : J → Set α) (hΩ : ∀ j : J, MeasurableSet (Ω j)) :
    MeasurableSet (⋃ j, Ω j) ∧ MeasurableSet (⋂ j, Ω j) := by
  first
  | exact _root_.measurableSet_iUnion_iInter_of_countable
  | exact _root_.measurableSet_iUnion_iInter_of_countable (α := α) (J := J) (Ω := Ω) (hΩ := hΩ)
  | solve | apply _root_.measurableSet_iUnion_iInter_of_countable <;> assumption
  | solve | symm; apply _root_.measurableSet_iUnion_iInter_of_countable <;> assumption

#print axioms recovered_28
alias «measurableSet_iUnion_iInter_of_countable» := recovered_28

lemma recovered_29 (n : ℕ) (a b : Fin n → ℝ) :
    IsOpen {x : Fin n → ℝ | ∀ i : Fin n, a i < x i ∧ x i < b i} := by
  have hOpenIoo : ∀ i ∈ (Set.univ : Set (Fin n)), IsOpen (Set.Ioo (a i) (b i)) := by
    intro i hi
    exact isOpen_Ioo
  have hPi :
      IsOpen ((Set.univ : Set (Fin n)).pi (fun i => Set.Ioo (a i) (b i))) := by
    exact isOpen_set_pi (Set.toFinite (Set.univ : Set (Fin n))) hOpenIoo
  have hEq :
      {x : Fin n → ℝ | ∀ i : Fin n, a i < x i ∧ x i < b i} =
        ((Set.univ : Set (Fin n)).pi (fun i => Set.Ioo (a i) (b i))) := by
    ext x
    simp [Set.mem_pi]
  rw [hEq]
  exact hPi
#print axioms recovered_29
alias «helperForLemma_7_8_coordinateOpenBox_isOpen_fun» := recovered_29

lemma recovered_30 (n : ℕ)
    (E : Set (Fin n → ℝ)) (hE : IsOpen E) {x : Fin n → ℝ} (hx : x ∈ E) :
    ∃ a b : Fin n → ℝ,
      x ∈ {y : Fin n → ℝ | ∀ i : Fin n, a i < y i ∧ y i < b i} ∧
      {y : Fin n → ℝ | ∀ i : Fin n, a i < y i ∧ y i < b i} ⊆ E := by
  first
  | exact _root_.CoordinateBox.exists_subset_of_mem_open
  | exact _root_.CoordinateBox.exists_subset_of_mem_open (n := n) (E := E) (hE := hE) (x := x) (hx := hx)
  | solve | apply _root_.CoordinateBox.exists_subset_of_mem_open <;> assumption
  | solve | symm; apply _root_.CoordinateBox.exists_subset_of_mem_open <;> assumption

#print axioms recovered_30
alias «helperForLemma_7_8_exists_coordinateOpenBox_subset_of_mem_fun» := recovered_30

lemma recovered_31 (n : ℕ)
    (E : Set (Fin n → ℝ)) (hE : IsOpen E) :
    let I0 := {ab : (Fin n → ℝ) × (Fin n → ℝ) |
      {x : Fin n → ℝ | ∀ i : Fin n, ab.1 i < x i ∧ x i < ab.2 i} ⊆ E}
    E = ⋃ k : I0, {x : Fin n → ℝ | ∀ i : Fin n, k.1.1 i < x i ∧ x i < k.1.2 i} := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Topology.CoordinateBox.0.CoordinateBox.eq_iUnion_boxes_subset")
  | exact (recoveryPrivate% "_private.ReasLib.Topology.CoordinateBox.0.CoordinateBox.eq_iUnion_boxes_subset") (n := n) (E := E) (hE := hE)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Topology.CoordinateBox.0.CoordinateBox.eq_iUnion_boxes_subset") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Topology.CoordinateBox.0.CoordinateBox.eq_iUnion_boxes_subset") <;> assumption

#print axioms recovered_31
alias «helperForLemma_7_8_eq_iUnion_all_boxes_subset_fun» := recovered_31

lemma recovered_32 (n : ℕ)
    (E : Set (Fin n → ℝ)) (hE : IsOpen E) :
    ∃ T : Set {ab : (Fin n → ℝ) × (Fin n → ℝ) |
          {x : Fin n → ℝ | ∀ i : Fin n, ab.1 i < x i ∧ x i < ab.2 i} ⊆ E},
      T.Countable ∧
      E = ⋃ k ∈ T, {x : Fin n → ℝ | ∀ i : Fin n, k.1.1 i < x i ∧ x i < k.1.2 i} := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Topology.CoordinateBox.0.CoordinateBox.exists_countable_subcover")
  | exact (recoveryPrivate% "_private.ReasLib.Topology.CoordinateBox.0.CoordinateBox.exists_countable_subcover") (n := n) (E := E) (hE := hE)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Topology.CoordinateBox.0.CoordinateBox.exists_countable_subcover") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Topology.CoordinateBox.0.CoordinateBox.exists_countable_subcover") <;> assumption

#print axioms recovered_32
alias «helperForLemma_7_8_countable_subcover_of_all_boxes_fun» := recovered_32

lemma recovered_33 (n : ℕ)
    (E : Set (Fin n → ℝ)) (hE : IsOpen E) :
    ∃ (I : Type) (_hI : Countable I) (a b : I → Fin n → ℝ),
      E = ⋃ k : I, {x : Fin n → ℝ | ∀ i : Fin n, a k i < x i ∧ x i < b k i} := by
  first
  | exact _root_.CoordinateBox.isOpen_eq_iUnion_countable
  | exact _root_.CoordinateBox.isOpen_eq_iUnion_countable (n := n) (E := E) (hE := hE)
  | solve | apply _root_.CoordinateBox.isOpen_eq_iUnion_countable <;> assumption
  | solve | symm; apply _root_.CoordinateBox.isOpen_eq_iUnion_countable <;> assumption

#print axioms recovered_33
alias «helperForLemma_7_8_isOpen_eq_iUnion_countable_coordinateOpenBoxes_fun» := recovered_33

theorem recovered_34 (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : IsOpen E) :
    ∃ (I : Type) (_hI : Countable I) (a b : I → Fin n → ℝ),
      E = ⋃ k : I, {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a k i < x i ∧ x i < b k i} := by
  first
  | exact _root_.EuclideanSpace.isOpen_eq_iUnion_countable_coordinateBoxes
  | exact _root_.EuclideanSpace.isOpen_eq_iUnion_countable_coordinateBoxes (n := n) (E := E) (hE := hE)
  | solve | apply _root_.EuclideanSpace.isOpen_eq_iUnion_countable_coordinateBoxes <;> assumption
  | solve | symm; apply _root_.EuclideanSpace.isOpen_eq_iUnion_countable_coordinateBoxes <;> assumption

#print axioms recovered_34
alias «isOpen_eq_iUnion_countable_coordinateOpenBoxes» := recovered_34

lemma recovered_35 (n : ℕ) :
    (∀ E : Set (EuclideanSpace ℝ (Fin n)), IsOpen E → isLebesgueMeasurable n E) ∧
      (∀ E : Set (EuclideanSpace ℝ (Fin n)), IsClosed E → isLebesgueMeasurable n E) := by
  first
  | exact _root_.isLebesgueMeasurable_of_isOpen_or_isClosed
  | exact _root_.isLebesgueMeasurable_of_isOpen_or_isClosed (n := n)
  | solve | apply _root_.isLebesgueMeasurable_of_isOpen_or_isClosed <;> assumption
  | solve | symm; apply _root_.isLebesgueMeasurable_of_isOpen_or_isClosed <;> assumption

#print axioms recovered_35
alias «isLebesgueMeasurable_of_isOpen_or_isClosed» := recovered_35

theorem recovered_36 (n : ℕ)
    (A B : Set (EuclideanSpace ℝ (Fin n))) (hAB : A ⊆ B)
    (hBzero : MeasureTheory.volume B = 0) :
    isLebesgueMeasurable n A ∧ MeasureTheory.volume A = 0 := by
  first
  | exact _root_.MeasureTheory.Measure.isCaratheodory_and_measure_eq_zero_of_subset
  | exact _root_.MeasureTheory.Measure.isCaratheodory_and_measure_eq_zero_of_subset (n := n) (A := A) (B := B) (hAB := hAB) (hBzero := hBzero)
  | solve | apply _root_.MeasureTheory.Measure.isCaratheodory_and_measure_eq_zero_of_subset <;> assumption
  | solve | symm; apply _root_.MeasureTheory.Measure.isCaratheodory_and_measure_eq_zero_of_subset <;> assumption

#print axioms recovered_36
alias «isLebesgueMeasurable_and_volume_eq_zero_of_subset_of_volume_eq_zero» := recovered_36

lemma recovered_37 :
    let Qfun : Set (Fin 2 → ℝ) :=
      Set.univ.pi (fun _ : Fin 2 => Set.range (fun q : ℚ => (q : ℝ)))
    Qfun.Countable ∧ Dense Qfun := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.MeasureTheory.Lebesgue.Euclidean.0.MeasureTheory.Lebesgue.rationalFunctionSet_countable_dense")
  | solve | apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.Lebesgue.Euclidean.0.MeasureTheory.Lebesgue.rationalFunctionSet_countable_dense") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.Lebesgue.Euclidean.0.MeasureTheory.Lebesgue.rationalFunctionSet_countable_dense") <;> assumption

#print axioms recovered_37
alias «helperForProposition_7_16_rationalFunctionSet_countable_dense» := recovered_37

lemma recovered_38 :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | ∀ i : Fin 2, x i ∈ Set.range (fun q : ℚ => (q : ℝ))}
    Q.Countable ∧ Dense Q ∧ MeasureTheory.volume Q = 0 ∧ isLebesgueMeasurable 2 Q := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.MeasureTheory.Lebesgue.Euclidean.0.MeasureTheory.Lebesgue.rationalGrid_countable_dense_zero_isCaratheodory")
  | solve | apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.Lebesgue.Euclidean.0.MeasureTheory.Lebesgue.rationalGrid_countable_dense_zero_isCaratheodory") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.Lebesgue.Euclidean.0.MeasureTheory.Lebesgue.rationalGrid_countable_dense_zero_isCaratheodory") <;> assumption

#print axioms recovered_38
alias «helperForProposition_7_16_rationalGrid_countable_dense_zero_measurable» := recovered_38

lemma recovered_39 :
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1}
    isLebesgueMeasurable 2 U ∧ MeasureTheory.volume U = 1 := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.MeasureTheory.Lebesgue.Euclidean.0.MeasureTheory.Lebesgue.unitSquare_isCaratheodory_volume_one")
  | solve | apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.Lebesgue.Euclidean.0.MeasureTheory.Lebesgue.unitSquare_isCaratheodory_volume_one") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.Lebesgue.Euclidean.0.MeasureTheory.Lebesgue.unitSquare_isCaratheodory_volume_one") <;> assumption

#print axioms recovered_39
alias «helperForProposition_7_16_unitSquare_measurable_volume_one» := recovered_39

lemma recovered_40
    (A Q : Set (EuclideanSpace ℝ (Fin 2))) (hQDense : Dense Q) (hQSubset : Q ⊆ Aᶜ) :
    interior A = ∅ := by
  have hDenseCompl : Dense Aᶜ := Dense.mono hQSubset hQDense
  simpa using hDenseCompl.interior_compl
#print axioms recovered_40
alias «helperForProposition_7_16_emptyInterior_from_dense_complement» := recovered_40

theorem recovered_41 :
    let A : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | (∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1)} \
        {x | ∀ i : Fin 2, x i ∈ Set.range (fun q : ℚ => (q : ℝ))}
    isLebesgueMeasurable 2 A ∧ MeasureTheory.volume A = 1 ∧ interior A = ∅ := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1}
  let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ∀ i : Fin 2, x i ∈ Set.range (fun q : ℚ => (q : ℝ))}
  let A : Set (EuclideanSpace ℝ (Fin 2)) := U \ Q
  have hQ :
      Q.Countable ∧ Dense Q ∧ MeasureTheory.volume Q = 0 ∧ isLebesgueMeasurable 2 Q := by
    simpa [Q] using helperForProposition_7_16_rationalGrid_countable_dense_zero_measurable
  have hU : isLebesgueMeasurable 2 U ∧ MeasureTheory.volume U = 1 := by
    simpa [U] using helperForProposition_7_16_unitSquare_measurable_volume_one
  have hQComplMeas : isLebesgueMeasurable 2 Qᶜ := (measurableSet_properties 2).1 Q hQ.2.2.2
  have hAAsInterMeas : isLebesgueMeasurable 2 (U ∩ Qᶜ) :=
    ((measurableSet_properties 2).2.2.1 U Qᶜ hU.1 hQComplMeas).1
  have hAAsInter : A = U ∩ Qᶜ := by
    ext x
    simp [A]
  have hAMeas : isLebesgueMeasurable 2 A := by
    rw [hAAsInter]
    exact hAAsInterMeas
  have hInterVolumeZero : MeasureTheory.volume (U ∩ Q) = 0 :=
    MeasureTheory.measure_mono_null (by intro x hx; exact hx.2) hQ.2.2.1
  have hAVolume : MeasureTheory.volume A = 1 := by
    have hDiffVolume :
        MeasureTheory.volume (U \ Q) = MeasureTheory.volume U :=
      MeasureTheory.measure_diff_null' (μ := MeasureTheory.volume) (s₁ := U) (s₂ := Q)
        hInterVolumeZero
    calc
      MeasureTheory.volume A = MeasureTheory.volume (U \ Q) := by rfl
      _ = MeasureTheory.volume U := hDiffVolume
      _ = 1 := hU.2
  have hQSubsetACompl : Q ⊆ Aᶜ := by
    intro x hxQ hxA
    exact hxA.2 hxQ
  have hAInterior : interior A = ∅ :=
    helperForProposition_7_16_emptyInterior_from_dense_complement A Q hQ.2.1 hQSubsetACompl
  exact ⟨hAMeas, hAVolume, hAInterior⟩
#print axioms recovered_41
alias «unitSquare_diff_rationalPoints_isLebesgueMeasurable_volume_one_interior_empty» := recovered_41
end Section04
end Chap07



end Recovery_F_b81642562c4d7d1c7f4fd1d8
