import Lean
import Mathlib
import Analysis2_Tao_2022.Chap07.section02_part1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_799d43d3e16b8daa1bb09265



open scoped BigOperators

section Chap07
section Section02

/-  Definition 7.2 (Open box and volume): an open box in `ℝ^n` is specified by coordinate
bounds `a_i ≤ b_i`, corresponding to the product set `∏ i, (a_i, b_i)`. -/


def OpenBox.recovered_1 {n : ℕ} (B : OpenBox n) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i ∈ Set.Ioo (B.lower i) (B.upper i)}

/-  The volume of an open box, defined as the product of side lengths. -/

example : @OpenBox.recovered_1 = @_root_.OpenBox.toSet := rfl
#print axioms OpenBox.recovered_1

def OpenBox.recovered_2 {n : ℕ} (B : OpenBox n) : ℝ :=
  ∏ i, (B.upper i - B.lower i)

/-  Definition 7.3 (Covering by boxes): a family `(B_j)_{j ∈ J}` of boxes in `ℝ^n` covers
`Ω` when `Ω ⊆ ⋃ j, B_j`. -/

example : @OpenBox.recovered_2 = @_root_.OpenBox.volume := rfl
#print axioms OpenBox.recovered_2

def recovered_3 {n : ℕ} (Ω : Set (Fin n → ℝ)) {J : Type*} (B : J → OpenBox n) : Prop :=
  Ω ⊆ ⋃ j, (B j).toSet

/-  The raw cover-cost functional used to build `boxOuterMeasure`, normalized so that the
empty set has cost `0`. -/

example : @recovered_3 = @_root_.IsCoveredByBoxes := rfl
#print axioms recovered_3

noncomputable def recovered_4 (d : ℕ) (Ω : Set (Fin d → ℝ)) : ENNReal :=
  @ite ENNReal (Ω = (∅ : Set (Fin d → ℝ)))
    (show Decidable (Ω = (∅ : Set (Fin d → ℝ))) from
      (Classical.decEq (α := Set (Fin d → ℝ)) Ω (∅ : Set (Fin d → ℝ))))
    0
    (sInf
      {r : ENNReal |
        ∃ C : ℕ → OpenBox d,
          IsCoveredByBoxes Ω C ∧ r = ∑' j, ENNReal.ofReal ((C j).volume)})

/-  The normalized cover-cost functional vanishes on the empty set. -/

example : @recovered_4 = @_root_.boxOuterMeasureCoverCost := rfl
#print axioms recovered_4

lemma recovered_5 (d : ℕ) :
    boxOuterMeasureCoverCost d ∅ = 0 := by
  first
  | exact _root_.boxOuterMeasureCoverCost_empty
  | solve | apply _root_.boxOuterMeasureCoverCost_empty <;> assumption

#print axioms recovered_5

lemma recovered_6
    {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : Ω.Nonempty) :
    boxOuterMeasureCoverCost d Ω =
      sInf
        {r : ENNReal |
          ∃ C : ℕ → OpenBox d,
            IsCoveredByBoxes Ω C ∧ r = ∑' j, ENNReal.ofReal ((C j).volume)} := by
  first
  | exact _root_.boxOuterMeasureCoverCost_eq_rawInf_of_nonempty
  | solve | apply _root_.boxOuterMeasureCoverCost_eq_rawInf_of_nonempty <;> assumption

#print axioms recovered_6

noncomputable def recovered_7 (d : ℕ) : MeasureTheory.OuterMeasure (Fin d → ℝ) :=
  MeasureTheory.OuterMeasure.ofFunction
    (boxOuterMeasureCoverCost d)
    (boxOuterMeasureCoverCost_empty d)

/-  Defining infimum formula for `boxOuterMeasure` evaluated on a set `Ω`. -/

example : @recovered_7 = @_root_.boxOuterMeasure := rfl
#print axioms recovered_7

lemma recovered_8 (d : ℕ) (Ω : Set (Fin d → ℝ)) :
    boxOuterMeasure d Ω =
      ⨅ (t : ℕ → Set (Fin d → ℝ)) (_ : Ω ⊆ ⋃ i, t i),
        ∑' n, boxOuterMeasureCoverCost d (t n) := by
  first
  | exact _root_.boxOuterMeasure_apply
  | solve | apply _root_.boxOuterMeasure_apply <;> assumption

#print axioms recovered_8

lemma recovered_9
    {d : ℕ} {Ω : Set (Fin d → ℝ)} (B : ℕ → OpenBox d)
    (hcover : IsCoveredByBoxes Ω B) :
    boxOuterMeasure d Ω ≤ boxOuterMeasure d (⋃ j, (B j).toSet) := by
  first
  | exact _root_.helperForProposition_7_1_coverMonotone
  | solve | apply _root_.helperForProposition_7_1_coverMonotone <;> assumption

#print axioms recovered_9

lemma recovered_10
    {d : ℕ} (B : ℕ → OpenBox d) :
    boxOuterMeasure d (⋃ j, (B j).toSet) ≤ ∑' j, boxOuterMeasure d ((B j).toSet) := by
  first
  | exact _root_.helperForProposition_7_1_coverSubadditive
  | solve | apply _root_.helperForProposition_7_1_coverSubadditive <;> assumption

#print axioms recovered_10

lemma recovered_11
    {d : ℕ} (B : OpenBox d) :
    MeasureTheory.volume (B.toSet) = ENNReal.ofReal (B.volume) := by
  first
  | exact _root_.helperForProposition_7_1_openBoxVolume_eqMeasureVolume
  | solve | apply _root_.helperForProposition_7_1_openBoxVolume_eqMeasureVolume <;> assumption

#print axioms recovered_11

lemma recovered_12
    {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    MeasureTheory.volume Ω ≤ boxOuterMeasureCoverCost d Ω := by
  first
  | exact _root_.helperForProposition_7_1_volume_le_boxOuterMeasureCoverCost
  | solve | apply _root_.helperForProposition_7_1_volume_le_boxOuterMeasureCoverCost <;> assumption

#print axioms recovered_12

lemma recovered_13
    {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    MeasureTheory.volume Ω ≤ boxOuterMeasure d Ω := by
  first
  | exact _root_.helperForProposition_7_1_volume_le_boxOuterMeasure
  | solve | apply _root_.helperForProposition_7_1_volume_le_boxOuterMeasure <;> assumption

#print axioms recovered_13

lemma recovered_14
    {d : ℕ} (B : OpenBox d) (C : ℕ → OpenBox d)
    (hcover : IsCoveredByBoxes (B.toSet) C) :
    ENNReal.ofReal (B.volume) ≤ ∑' j, ENNReal.ofReal ((C j).volume) := by
  first
  | exact _root_.helperForProposition_7_1_openBoxCoverVolumeLowerBound
  | solve | apply _root_.helperForProposition_7_1_openBoxCoverVolumeLowerBound <;> assumption

#print axioms recovered_14

def recovered_15 (d : ℕ) : OpenBox (d + 1) where
  lower := fun _ => 0
  upper := fun _ => 0
  lower_le_upper := fun _ => le_rfl

/-  Helper for Proposition 7.1: the canonical positive-dimensional zero box has volume `0`. -/

example : @recovered_15 = @_root_.helperForProposition_7_1_zeroVolumeOpenBox := rfl
#print axioms recovered_15

lemma recovered_16 (d : ℕ) :
    (helperForProposition_7_1_zeroVolumeOpenBox d).volume = 0 := by
  first
  | exact _root_.helperForProposition_7_1_zeroVolumeOpenBox_volume
  | solve | apply _root_.helperForProposition_7_1_zeroVolumeOpenBox_volume <;> assumption

#print axioms recovered_16

lemma recovered_17
    (d : ℕ) (B : OpenBox (d + 1)) :
    boxOuterMeasure (d + 1) (B.toSet) = ENNReal.ofReal (B.volume) := by
  first
  | exact _root_.helperForProposition_7_1_openBoxOuterEqVolume
  | solve | apply _root_.helperForProposition_7_1_openBoxOuterEqVolume <;> assumption

#print axioms recovered_17

lemma recovered_18
    {Ω : Set (Fin 0 → ℝ)} (hΩ : Ω.Nonempty) :
    boxOuterMeasureCoverCost 0 Ω = (⊤ : ENNReal) := by
  first
  | exact _root_.boxOuterMeasureCoverCost_zeroDim_eq_top
  | solve | apply _root_.boxOuterMeasureCoverCost_zeroDim_eq_top <;> assumption

#print axioms recovered_18

lemma recovered_19 :
    boxOuterMeasure 0 (Set.univ : Set (Fin 0 → ℝ)) = ⊤ := by
  first
  | exact _root_.helperForProposition_7_1_boxOuterMeasure_zero_univ_eq_top
  | solve | apply _root_.helperForProposition_7_1_boxOuterMeasure_zero_univ_eq_top <;> assumption

#print axioms recovered_19

lemma recovered_20
    (B : ℕ → OpenBox 0) :
    (∑' j, boxOuterMeasure 0 ((B j).toSet)) = ∑' j, ENNReal.ofReal ((B j).volume) := by
  first
  | exact _root_.helperForProposition_7_1_tsumOuterEqTsumVolume_zeroDim
  | solve | apply _root_.helperForProposition_7_1_tsumOuterEqTsumVolume_zeroDim <;> assumption

#print axioms recovered_20

lemma recovered_21
    {d : ℕ} (B : ℕ → OpenBox d) :
    (∑' j, boxOuterMeasure d ((B j).toSet)) = ∑' j, ENNReal.ofReal ((B j).volume) := by
  first
  | exact _root_.helperForProposition_7_1_tsumOuterEqTsumVolume
  | solve | apply _root_.helperForProposition_7_1_tsumOuterEqTsumVolume <;> assumption

#print axioms recovered_21

lemma recovered_22
    {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    boxOuterMeasure d Ω ≤
      sInf
        {r : ENNReal |
          ∃ C : ℕ → OpenBox d,
            IsCoveredByBoxes Ω C ∧ r = ∑' j, ENNReal.ofReal ((C j).volume)} := by
  first
  | exact _root_.helperForProposition_7_1_infimumBound
  | solve | apply _root_.helperForProposition_7_1_infimumBound <;> assumption

#print axioms recovered_22

theorem recovered_23
    (d : ℕ) (Ω : Set (Fin d → ℝ)) (B : ℕ → OpenBox d) :
    (IsCoveredByBoxes Ω B →
      boxOuterMeasure d Ω ≤ boxOuterMeasure d (⋃ j, (B j).toSet) ∧
        boxOuterMeasure d (⋃ j, (B j).toSet) ≤ ∑' j, boxOuterMeasure d ((B j).toSet) ∧
          (∑' j, boxOuterMeasure d ((B j).toSet)) = ∑' j, ENNReal.ofReal ((B j).volume)) ∧
      boxOuterMeasure d Ω ≤
        sInf
          {r : ENNReal |
          ∃ C : ℕ → OpenBox d,
              IsCoveredByBoxes Ω C ∧ r = ∑' j, ENNReal.ofReal ((C j).volume)} := by
  first
  | exact _root_.proposition_7_1
  | solve | apply _root_.proposition_7_1 <;> assumption

#print axioms recovered_23

lemma recovered_24
    {n : ℕ} (m : MeasureTheory.OuterMeasure (Fin n → ℝ))
    (Ω : Set (Fin n → ℝ)) :
    0 ≤ m Ω ∧ m Ω ≤ ⊤ := by
  first
  | exact _root_.helperForLemma_7_1_rangeBounds
  | solve | apply _root_.helperForLemma_7_1_rangeBounds <;> assumption

#print axioms recovered_24

lemma recovered_25
    {n : ℕ} (m : MeasureTheory.OuterMeasure (Fin n → ℝ))
    {A B : Set (Fin n → ℝ)} (hAB : A ⊆ B) :
    m A ≤ m B := by
  first
  | exact _root_.helperForLemma_7_1_monotone
  | solve | apply _root_.helperForLemma_7_1_monotone <;> assumption

#print axioms recovered_25

lemma recovered_26
    {n : ℕ} (m : MeasureTheory.OuterMeasure (Fin n → ℝ))
    {J : Type*} (s : Finset J) (A : J → Set (Fin n → ℝ)) :
    m (⋃ j ∈ s, A j) ≤ Finset.sum s (fun j => m (A j)) := by
  first
  | exact _root_.helperForLemma_7_1_finiteSubadditivity
  | solve | apply _root_.helperForLemma_7_1_finiteSubadditivity <;> assumption

#print axioms recovered_26

lemma recovered_27
    {n : ℕ} (m : MeasureTheory.OuterMeasure (Fin n → ℝ))
    {J : Type*} [Countable J] (A : J → Set (Fin n → ℝ)) :
    m (⋃ j, A j) ≤ ∑' j, m (A j) := by
  first
  | exact _root_.helperForLemma_7_1_countableSubadditivity
  | solve | apply _root_.helperForLemma_7_1_countableSubadditivity <;> assumption

#print axioms recovered_27

lemma recovered_28
    {n : ℕ} (m : MeasureTheory.OuterMeasure (Fin n → ℝ)) :
    ((∀ (Ω : Set (Fin n → ℝ)) (x : Fin n → ℝ),
        m ((fun y : Fin n → ℝ => x + y) '' Ω) = m Ω) →
      ∀ (Ω : Set (Fin n → ℝ)) (x : Fin n → ℝ),
        m ((fun y : Fin n → ℝ => x + y) '' Ω) = m Ω) := by
  first
  | exact _root_.helperForLemma_7_1_translationInvariant_passthrough
  | solve | apply _root_.helperForLemma_7_1_translationInvariant_passthrough <;> assumption

#print axioms recovered_28

theorem recovered_29
    (n : ℕ) (m : MeasureTheory.OuterMeasure (Fin n → ℝ)) :
    m ∅ = 0 ∧
      (∀ Ω : Set (Fin n → ℝ), 0 ≤ m Ω ∧ m Ω ≤ ⊤) ∧
      (∀ ⦃A B : Set (Fin n → ℝ)⦄, A ⊆ B → m A ≤ m B) ∧
      (∀ {J : Type*} (s : Finset J) (A : J → Set (Fin n → ℝ)),
        m (⋃ j ∈ s, A j) ≤ Finset.sum s (fun j => m (A j))) ∧
      (∀ {J : Type*} [Countable J] (A : J → Set (Fin n → ℝ)),
        m (⋃ j, A j) ≤ ∑' j, m (A j)) ∧
      ((∀ (Ω : Set (Fin n → ℝ)) (x : Fin n → ℝ),
          m ((fun y : Fin n → ℝ => x + y) '' Ω) = m Ω) →
        ∀ (Ω : Set (Fin n → ℝ)) (x : Fin n → ℝ),
          m ((fun y : Fin n → ℝ => x + y) '' Ω) = m Ω) := by
  first
  | exact _root_.outerMeasure_properties
  | solve | apply _root_.outerMeasure_properties <;> assumption

#print axioms recovered_29

lemma recovered_30 (a b : Fin 0 → ℝ) :
    (Set.Icc a b : Set (Fin 0 → ℝ)) = Set.univ := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_Icc_eq_univ
  | solve | apply _root_.helperForProposition_7_2_zeroDim_Icc_eq_univ <;> assumption

#print axioms recovered_30

lemma recovered_31 (a b : Fin 0 → ℝ) :
    boxOuterMeasure 0 (Set.Icc a b) = (⊤ : ENNReal) := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_Icc_measure_eq_top
  | solve | apply _root_.helperForProposition_7_2_zeroDim_Icc_measure_eq_top <;> assumption

#print axioms recovered_31

lemma recovered_32 (a b : Fin 0 → ℝ) :
    ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) = 1 := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_rhs_eq_one
  | solve | apply _root_.helperForProposition_7_2_zeroDim_rhs_eq_one <;> assumption

#print axioms recovered_32

lemma recovered_33 :
    (∀ i : Fin 0, (Fin.elim0 i : ℝ) ≤ Fin.elim0 i) ∧
      boxOuterMeasure 0 (Set.Icc (Fin.elim0 : Fin 0 → ℝ) Fin.elim0) = (⊤ : ENNReal) ∧
      ENNReal.ofReal (∏ i : Fin 0, (Fin.elim0 i - Fin.elim0 i)) = (1 : ENNReal) := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_canonical_payload
  | solve | apply _root_.helperForProposition_7_2_zeroDim_canonical_payload <;> assumption

#print axioms recovered_33

lemma recovered_34 (a b : Fin 0 → ℝ) :
    ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) ≠ (⊤ : ENNReal) := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_rhs_ne_top
  | solve | apply _root_.helperForProposition_7_2_zeroDim_rhs_ne_top <;> assumption

#print axioms recovered_34

lemma recovered_35 (a b : Fin 0 → ℝ) :
    ∀ i, a i ≤ b i := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_vacuous_bounds
  | solve | apply _root_.helperForProposition_7_2_zeroDim_vacuous_bounds <;> assumption

#print axioms recovered_35

lemma recovered_36 (a b : Fin 0 → ℝ) :
    (⊤ : ENNReal) ≠ ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_top_ne_rhs
  | solve | apply _root_.helperForProposition_7_2_zeroDim_top_ne_rhs <;> assumption

#print axioms recovered_36

lemma recovered_37 :
    boxOuterMeasure 0 (Set.univ : Set (Fin 0 → ℝ)) ≠ (1 : ENNReal) := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_univ_measure_ne_one
  | solve | apply _root_.helperForProposition_7_2_zeroDim_univ_measure_ne_one <;> assumption

#print axioms recovered_37

lemma recovered_38 (a b : Fin 0 → ℝ) :
    boxOuterMeasure 0 (Set.Icc a b) ≠ (1 : ENNReal) := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_Icc_measure_ne_one
  | solve | apply _root_.helperForProposition_7_2_zeroDim_Icc_measure_ne_one <;> assumption

#print axioms recovered_38

lemma recovered_39 (a b : Fin 0 → ℝ) :
    boxOuterMeasure 0 (Set.Icc a b) ≠ ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_formula_false
  | solve | apply _root_.helperForProposition_7_2_zeroDim_formula_false <;> assumption

#print axioms recovered_39

lemma recovered_40
    (a b : Fin 0 → ℝ) (_h : ∀ i, a i ≤ b i) :
    boxOuterMeasure 0 (Set.Icc a b) ≠ ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_bounds_instance_false
  | solve | apply _root_.helperForProposition_7_2_zeroDim_bounds_instance_false <;> assumption

#print axioms recovered_40

lemma recovered_41 (a b : Fin 0 → ℝ) :
    ((∀ i, a i ≤ b i) →
      boxOuterMeasure 0 (Set.Icc a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) ↔ False := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_implication_shape_iff_false
  | solve | apply _root_.helperForProposition_7_2_zeroDim_implication_shape_iff_false <;> assumption

#print axioms recovered_41

lemma recovered_42 :
    ¬ ∃ (a b : Fin 0 → ℝ), (∀ i, a i ≤ b i) ∧
      boxOuterMeasure 0 (Set.Icc a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_no_bounded_solution
  | solve | apply _root_.helperForProposition_7_2_zeroDim_no_bounded_solution <;> assumption

#print axioms recovered_42

lemma recovered_43
    (a b : Fin 0 → ℝ) (_h : ∀ i, a i ≤ b i)
    (hEq :
      boxOuterMeasure 0 (Set.Icc a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_instance_implies_false
  | solve | apply _root_.helperForProposition_7_2_zeroDim_instance_implies_false <;> assumption

#print axioms recovered_43

lemma recovered_44
    (a b : Fin 0 → ℝ)
    (hEq :
      boxOuterMeasure 0 (Set.Icc a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_equality_implies_false
  | solve | apply _root_.helperForProposition_7_2_zeroDim_equality_implies_false <;> assumption

#print axioms recovered_44

lemma recovered_45 :
    ∃ (a b : Fin 0 → ℝ), (∀ i, a i ≤ b i) ∧
      boxOuterMeasure 0 (Set.Icc a b) ≠ ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_counterexample
  | solve | apply _root_.helperForProposition_7_2_zeroDim_counterexample <;> assumption

#print axioms recovered_45

lemma recovered_46 :
    ∃ (n : ℕ) (a b : Fin n → ℝ), (∀ i, a i ≤ b i) ∧
      boxOuterMeasure n (Set.Icc a b) ≠ ENNReal.ofReal (∏ i, (b i - a i)) := by
  first
  | exact _root_.helperForProposition_7_2_exists_dimensionwise_counterexample
  | solve | apply _root_.helperForProposition_7_2_exists_dimensionwise_counterexample <;> assumption

#print axioms recovered_46

lemma recovered_47
    (hEq :
      boxOuterMeasure 0 (Set.Icc (Fin.elim0 : Fin 0 → ℝ) Fin.elim0) =
        ENNReal.ofReal (∏ i : Fin 0, (Fin.elim0 i - Fin.elim0 i))) :
    (⊤ : ENNReal) = (1 : ENNReal) := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_specialization_forces_top_eq_one
  | solve | apply _root_.helperForProposition_7_2_zeroDim_specialization_forces_top_eq_one <;> assumption

#print axioms recovered_47

lemma recovered_48
    (hEq :
      boxOuterMeasure 0 (Set.Icc (Fin.elim0 : Fin 0 → ℝ) Fin.elim0) =
        ENNReal.ofReal (∏ i : Fin 0, (Fin.elim0 i - Fin.elim0 i))) : False := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_specialization_contradiction
  | solve | apply _root_.helperForProposition_7_2_zeroDim_specialization_contradiction <;> assumption

#print axioms recovered_48

lemma recovered_49 :
    ¬ (∀ (a b : Fin 0 → ℝ), (∀ i, a i ≤ b i) →
      boxOuterMeasure 0 (Set.Icc a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_family_false
  | solve | apply _root_.helperForProposition_7_2_zeroDim_family_false <;> assumption

#print axioms recovered_49

lemma recovered_50 :
    ¬ (∀ (a b : Fin 0 → ℝ) (h : ∀ i, a i ≤ b i),
      boxOuterMeasure 0 (Set.Icc a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_family_explicitBounds_false
  | solve | apply _root_.helperForProposition_7_2_zeroDim_family_explicitBounds_false <;> assumption

#print axioms recovered_50

lemma recovered_51 :
    ¬ (∀ n (a b : Fin n → ℝ), (∀ i, a i ≤ b i) →
      boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) := by
  first
  | exact _root_.helperForProposition_7_2_universal_formula_false
  | solve | apply _root_.helperForProposition_7_2_universal_formula_false <;> assumption

#print axioms recovered_51

lemma recovered_52
    (hAll :
      ∀ n (a b : Fin n → ℝ), (∀ i, a i ≤ b i) →
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForProposition_7_2_universal_formula_implies_false
  | solve | apply _root_.helperForProposition_7_2_universal_formula_implies_false <;> assumption

#print axioms recovered_52

lemma recovered_53 :
    IsEmpty (∀ n (a b : Fin n → ℝ), (∀ i, a i ≤ b i) →
      boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) := by
  first
  | exact _root_.helperForProposition_7_2_universalImplicationShape_isEmpty
  | solve | apply _root_.helperForProposition_7_2_universalImplicationShape_isEmpty <;> assumption

#print axioms recovered_53

lemma recovered_54 :
    ((∀ n (a b : Fin n → ℝ), (∀ i, a i ≤ b i) →
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) ↔ False) := by
  first
  | exact _root_.helperForProposition_7_2_universalImplicationShape_iff_false
  | solve | apply _root_.helperForProposition_7_2_universalImplicationShape_iff_false <;> assumption

#print axioms recovered_54

lemma recovered_55
    (n : ℕ)
    (hAtDim :
      ∀ (a b : Fin n → ℝ), (∀ i, a i ≤ b i) →
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    n ≠ 0 := by
  first
  | exact _root_.helperForProposition_7_2_fixedDimension_family_forces_nonzero
  | solve | apply _root_.helperForProposition_7_2_fixedDimension_family_forces_nonzero <;> assumption

#print axioms recovered_55

lemma recovered_56
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    (0 : ℕ) ≠ 0 := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_zero_ne_zero
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_zero_ne_zero <;> assumption

#print axioms recovered_56

lemma recovered_57
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    boxOuterMeasure 0 (Set.Icc (Fin.elim0 : Fin 0 → ℝ) Fin.elim0) =
      ENNReal.ofReal (∏ i : Fin 0, (Fin.elim0 i - Fin.elim0 i)) := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_zeroDim_specialization
  | solve | apply _root_.helperForProposition_7_2_targetShape_zeroDim_specialization <;> assumption

#print axioms recovered_57

lemma recovered_58
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    (⊤ : ENNReal) = (1 : ENNReal) := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_top_eq_one
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_top_eq_one <;> assumption

#print axioms recovered_58

lemma recovered_59
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_false_via_top_eq_one
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_false_via_top_eq_one <;> assumption

#print axioms recovered_59

lemma recovered_60
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_implies_false
  | solve | apply _root_.helperForProposition_7_2_targetShape_implies_false <;> assumption

#print axioms recovered_60

lemma recovered_61 :
    ¬ (∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
      boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_not_satisfiable
  | solve | apply _root_.helperForProposition_7_2_targetShape_not_satisfiable <;> assumption

#print axioms recovered_61

lemma recovered_62 :
    ¬ Nonempty (∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
      boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_not_nonempty
  | solve | apply _root_.helperForProposition_7_2_targetShape_not_nonempty <;> assumption

#print axioms recovered_62

lemma recovered_63 :
    IsEmpty (∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
      boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_isEmpty
  | solve | apply _root_.helperForProposition_7_2_targetShape_isEmpty <;> assumption

#print axioms recovered_63

lemma recovered_64 :
    ((∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) ↔ False) := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_iff_false
  | solve | apply _root_.helperForProposition_7_2_targetShape_iff_false <;> assumption

#print axioms recovered_64

lemma recovered_65
    {n : ℕ} {a b : Fin n → ℝ}
    (hn : n = 0)
    (hEq : boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    False := by
  first
  | exact _root_.singleInstance_zeroDim_contradiction
  | solve | apply _root_.singleInstance_zeroDim_contradiction <;> assumption

#print axioms recovered_65

lemma recovered_66
    {n : ℕ} {a b : Fin n → ℝ}
    (hEq : boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    ∃ d : ℕ, n = d + 1 := by
  first
  | exact _root_.helperForProposition_7_2_singleInstance_forces_positive_dimension
  | solve | apply _root_.helperForProposition_7_2_singleInstance_forces_positive_dimension <;> assumption

#print axioms recovered_66

lemma recovered_67
    {n : ℕ} {a b : Fin n → ℝ}
    (hEq : boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    n ≠ 0 := by
  first
  | exact _root_.helperForProposition_7_2_singleInstance_forces_nonzero
  | solve | apply _root_.helperForProposition_7_2_singleInstance_forces_nonzero <;> assumption

#print axioms recovered_67

lemma recovered_68
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    ∃ d : ℕ, (0 : ℕ) = d + 1 := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_zero_eq_succ
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_zero_eq_succ <;> assumption

#print axioms recovered_68

lemma recovered_69
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    ∀ n : ℕ, n ≠ 0 := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_all_dimensions_nonzero
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_all_dimensions_nonzero <;> assumption

#print axioms recovered_69

lemma recovered_70
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    (⊤ = (1 : ENNReal)) ∧ ((0 : ℕ) ≠ 0) := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_two_contradiction_routes
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_two_contradiction_routes <;> assumption

#print axioms recovered_70

lemma recovered_71
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    (0 : ℕ) = 1 := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_zero_eq_one
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_zero_eq_one <;> assumption

#print axioms recovered_71

lemma recovered_72
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_false_via_zero_eq_one
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_false_via_zero_eq_one <;> assumption

#print axioms recovered_72

lemma recovered_73
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_false_via_nat
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_false_via_nat <;> assumption

#print axioms recovered_73

lemma recovered_74
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    ∀ n : ℕ, 0 < n := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_all_dimensions_positive
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_all_dimensions_positive <;> assumption

#print axioms recovered_74

lemma recovered_75
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    (0 : ℕ) < 0 := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_zero_lt_zero
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_zero_lt_zero <;> assumption

#print axioms recovered_75

lemma recovered_76
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_false_via_lt_irrefl
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_false_via_lt_irrefl <;> assumption

#print axioms recovered_76

lemma recovered_77
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    ∀ (a b : Fin 0 → ℝ) (h : ∀ i, a i ≤ b i),
      boxOuterMeasure 0 (Set.Icc a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_implies_zeroDim_family
  | solve | apply _root_.helperForProposition_7_2_targetShape_implies_zeroDim_family <;> assumption

#print axioms recovered_77

lemma recovered_78
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_false_via_zeroDim_family
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_false_via_zeroDim_family <;> assumption

#print axioms recovered_78

lemma recovered_79 :
    boxOuterMeasure 0 (Set.Icc (Fin.elim0 : Fin 0 → ℝ) Fin.elim0) ≠
      ENNReal.ofReal (∏ i : Fin 0, (Fin.elim0 i - Fin.elim0 i)) := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_canonical_equality_ne
  | solve | apply _root_.helperForProposition_7_2_zeroDim_canonical_equality_ne <;> assumption

#print axioms recovered_79

lemma recovered_80
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_false_via_lt_irrefl
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_false_via_lt_irrefl <;> assumption

#print axioms recovered_80

lemma recovered_81
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    boxOuterMeasure 0 (Set.univ : Set (Fin 0 → ℝ)) = (1 : ENNReal) := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_zeroDim_univ_measure_eq_one
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_zeroDim_univ_measure_eq_one <;> assumption

#print axioms recovered_81

lemma recovered_82
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_false_via_lt_irrefl
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_false_via_lt_irrefl <;> assumption

#print axioms recovered_82

lemma recovered_83
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_false_via_lt_irrefl
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_false_via_lt_irrefl <;> assumption

#print axioms recovered_83

lemma recovered_84 :
    IsEmpty (∀ (a b : Fin 0 → ℝ) (h : ∀ i, a i ≤ b i),
      boxOuterMeasure 0 (Set.Icc a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) := by
  first
  | exact _root_.helperForProposition_7_2_zeroDim_family_isEmpty
  | solve | apply _root_.helperForProposition_7_2_zeroDim_family_isEmpty <;> assumption

#print axioms recovered_84

lemma recovered_85
    (hTarget :
      ∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
        boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_forces_false_via_lt_irrefl
  | solve | apply _root_.helperForProposition_7_2_targetShape_forces_false_via_lt_irrefl <;> assumption

#print axioms recovered_85

lemma recovered_86 :
    ¬ (∀ (n : ℕ) (a b : Fin n → ℝ) (_h : ∀ i, a i ≤ b i),
      boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) := by
  first
  | exact _root_.helperForProposition_7_2_targetShape_negated
  | solve | apply _root_.helperForProposition_7_2_targetShape_negated <;> assumption

#print axioms recovered_86

lemma recovered_87
    {n : ℕ} (hn : 0 < n) :
    ∃ d : ℕ, n = d + 1 := by
  first
  | exact _root_.helperForProposition_7_2_positiveDim_eq_succ
  | solve | apply _root_.helperForProposition_7_2_positiveDim_eq_succ <;> assumption

#print axioms recovered_87

lemma recovered_88
    {d : ℕ} (a b : Fin (d + 1) → ℝ) (h : ∀ i, a i ≤ b i)
    (C : ℕ → OpenBox (d + 1))
    (hcover : IsCoveredByBoxes (Set.Icc a b) C) :
    ENNReal.ofReal (∏ i : Fin (d + 1), (b i - a i)) ≤
      ∑' j, ENNReal.ofReal ((C j).volume) := by
  first
  | exact _root_.helperForProposition_7_2_closedBox_volume_le_coverSum
  | solve | apply _root_.helperForProposition_7_2_closedBox_volume_le_coverSum <;> assumption

#print axioms recovered_88

lemma recovered_89
    {d : ℕ} (a b : Fin (d + 1) → ℝ) (h : ∀ i, a i ≤ b i) :
    ENNReal.ofReal (∏ i : Fin (d + 1), (b i - a i)) ≤
      boxOuterMeasure (d + 1) (Set.Icc a b) := by
  first
  | exact _root_.helperForProposition_7_2_closedBox_outer_ge_volume
  | solve | apply _root_.helperForProposition_7_2_closedBox_outer_ge_volume <;> assumption

#print axioms recovered_89
end Section02
end Chap07



end Recovery_F_799d43d3e16b8daa1bb09265
