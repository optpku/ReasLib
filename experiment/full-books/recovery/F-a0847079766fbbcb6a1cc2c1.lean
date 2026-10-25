import Lean
import Mathlib
import Analysis2_Tao_2022.Chap07.section02_part4
import ReasLib.MeasureTheory.Lebesgue
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a0847079766fbbcb6a1cc2c1



open scoped BigOperators

section Chap07
section Section02

                                                                                              
                                                                    

theorem recovered_0
    (n : ℕ) (A : ℕ → Set (Fin n → ℝ))
    (h_measurable : ∀ j,
      MeasureTheory.NullMeasurableSet (A j)
        (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)))
    (h_step : ∀ j, A j ⊆ A (j + 1)) :
    Filter.Tendsto
      (fun j : ℕ => (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) (A j))
      Filter.atTop
      (nhds ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) (⋃ j, A j))) := by
  first
  | exact _root_.proposition_7_8
  | exact _root_.proposition_7_8 (n := n) (A := A) (h_measurable := h_measurable) (h_step := h_step)
  | solve | apply _root_.proposition_7_8 <;> assumption
  | solve | symm; apply _root_.proposition_7_8 <;> assumption

#print axioms recovered_0

theorem recovered_1
    (n : ℕ)
    (A : ℕ → Set
      (MeasureTheory.NullMeasurableSpace (Fin n → ℝ)
        (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))))
    (h_measurable : ∀ j, MeasurableSet (A j))
    (h_step : ∀ j, A (j + 1) ⊆ A j)
    (h_finite : MeasureTheory.volume.completion (A 0) < ⊤) :
    Filter.Tendsto
      (fun j : ℕ => MeasureTheory.volume.completion (A j))
      Filter.atTop
      (nhds (MeasureTheory.volume.completion (⋂ j, A j))) := by
  first
  | exact _root_.proposition_7_9
  | exact _root_.proposition_7_9 (n := n) (A := A) (h_measurable := h_measurable) (h_step := h_step) (h_finite := h_finite)
  | solve | apply _root_.proposition_7_9 <;> assumption
  | solve | symm; apply _root_.proposition_7_9 <;> assumption

#print axioms recovered_1

lemma recovered_2 (q : ℤ) :
    Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹) =
      (∅ : Set (Fin 0 → ℝ)) := by
  first
  | exact _root_.helperForProposition_7_10_ioo_finZero_eq_empty
  | exact _root_.helperForProposition_7_10_ioo_finZero_eq_empty (q := q)
  | solve | apply _root_.helperForProposition_7_10_ioo_finZero_eq_empty <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_ioo_finZero_eq_empty <;> assumption

#print axioms recovered_2

lemma recovered_3 (q : ℤ) :
    Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹) =
      (Set.univ : Set (Fin 0 → ℝ)) := by
  first
  | exact _root_.helperForProposition_7_10_icc_finZero_eq_univ
  | exact _root_.helperForProposition_7_10_icc_finZero_eq_univ (q := q)
  | solve | apply _root_.helperForProposition_7_10_icc_finZero_eq_univ <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_icc_finZero_eq_univ <;> assumption

#print axioms recovered_3

lemma recovered_4 (q : ℤ) :
    Set.pi (Set.univ : Set (Fin 0))
        (fun _ : Fin 0 => Set.Ioo (0 : ℝ) ((q : ℝ)⁻¹)) =
      (Set.univ : Set (Fin 0 → ℝ)) := by
  first
  | exact _root_.helperForProposition_7_10_piOpen_finZero_eq_univ
  | exact _root_.helperForProposition_7_10_piOpen_finZero_eq_univ (q := q)
  | solve | apply _root_.helperForProposition_7_10_piOpen_finZero_eq_univ <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_piOpen_finZero_eq_univ <;> assumption

#print axioms recovered_4

lemma recovered_5 (q : ℤ) :
    Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹) ≠
      Set.pi (Set.univ : Set (Fin 0))
        (fun _ : Fin 0 => Set.Ioo (0 : ℝ) ((q : ℝ)⁻¹)) := by
  first
  | exact _root_.helperForProposition_7_10_ioo_ne_piOpen_finZero
  | exact _root_.helperForProposition_7_10_ioo_ne_piOpen_finZero (q := q)
  | solve | apply _root_.helperForProposition_7_10_ioo_ne_piOpen_finZero <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_ioo_ne_piOpen_finZero <;> assumption

#print axioms recovered_5

lemma recovered_6 (q : ℤ) :
    (MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
        (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) = 0 := by
  first
  | exact _root_.helperForProposition_7_10_volume_ioo_finZero
  | exact _root_.helperForProposition_7_10_volume_ioo_finZero (q := q)
  | solve | apply _root_.helperForProposition_7_10_volume_ioo_finZero <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_volume_ioo_finZero <;> assumption

#print axioms recovered_6

lemma recovered_7 (q : ℤ) :
    ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ))) = 1 := by
  first
  | exact _root_.helperForProposition_7_10_rhs_at_zero
  | exact _root_.helperForProposition_7_10_rhs_at_zero (q := q)
  | solve | apply _root_.helperForProposition_7_10_rhs_at_zero <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_rhs_at_zero <;> assumption

#print axioms recovered_7

lemma recovered_8 (q : ℤ) :
    ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
        (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
      ENNReal.ofReal ((q : ℝ) ^ (-((0 : ℕ) : ℤ)))) ↔ ((0 : ENNReal) = 1) := by
  first
  | exact _root_.helperForProposition_7_10_openGoal_finZero_iff_zero_eq_one
  | exact _root_.helperForProposition_7_10_openGoal_finZero_iff_zero_eq_one (q := q)
  | solve | apply _root_.helperForProposition_7_10_openGoal_finZero_iff_zero_eq_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_openGoal_finZero_iff_zero_eq_one <;> assumption

#print axioms recovered_8

lemma recovered_9 (q : ℤ) :
    ¬ ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-((0 : ℕ) : ℤ)))) := by
  first
  | exact _root_.helperForProposition_7_10_openGoal_finZero_false
  | exact _root_.helperForProposition_7_10_openGoal_finZero_false (q := q)
  | solve | apply _root_.helperForProposition_7_10_openGoal_finZero_false <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_openGoal_finZero_false <;> assumption

#print axioms recovered_9

lemma recovered_10 (q : ℤ) :
    (MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
        (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
      ENNReal.ofReal ((q : ℝ) ^ (-((0 : ℕ) : ℤ))) := by
  first
  | exact _root_.helperForProposition_7_10_closedGoal_finZero_true
  | exact _root_.helperForProposition_7_10_closedGoal_finZero_true (q := q)
  | solve | apply _root_.helperForProposition_7_10_closedGoal_finZero_true <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_closedGoal_finZero_true <;> assumption

#print axioms recovered_10

lemma recovered_11 (q : ℤ) :
    ((((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-((0 : ℕ) : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-((0 : ℕ) : ℤ))))) ↔
      ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-((0 : ℕ) : ℤ))))) := by
  first
  | exact _root_.helperForProposition_7_10_conj_finZero_iff_openGoal
  | exact _root_.helperForProposition_7_10_conj_finZero_iff_openGoal (q := q)
  | solve | apply _root_.helperForProposition_7_10_conj_finZero_iff_openGoal <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_conj_finZero_iff_openGoal <;> assumption

#print axioms recovered_11

lemma recovered_12 (q : ℤ) :
    ¬ (((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-((0 : ℕ) : ℤ)))) ∧
      ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-((0 : ℕ) : ℤ))))) := by
  first
  | exact _root_.helperForProposition_7_10_conj_finZero_false
  | exact _root_.helperForProposition_7_10_conj_finZero_false (q := q)
  | solve | apply _root_.helperForProposition_7_10_conj_finZero_false <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_conj_finZero_false <;> assumption

#print axioms recovered_12

lemma recovered_13 (q : ℤ) :
    (MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
        (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) <
      (MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
        (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) := by
  first
  | exact _root_.helperForProposition_7_10_volume_ioo_lt_volume_icc_finZero
  | exact _root_.helperForProposition_7_10_volume_ioo_lt_volume_icc_finZero (q := q)
  | solve | apply _root_.helperForProposition_7_10_volume_ioo_lt_volume_icc_finZero <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_volume_ioo_lt_volume_icc_finZero <;> assumption

#print axioms recovered_13

lemma recovered_14
    (q : ℤ) :
    ¬ ((((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) ∧
          ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))))) := by
  first
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_false_via_strictVolumes
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_false_via_strictVolumes (q := q)
  | solve | apply _root_.helperForProposition_7_10_targetBranch_finZero_false_via_strictVolumes <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetBranch_finZero_false_via_strictVolumes <;> assumption

#print axioms recovered_14

lemma recovered_15 (q : ℤ) :
    ((((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-((0 : ℕ) : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-((0 : ℕ) : ℤ))))) ↔ False) := by
  first
  | exact _root_.helperForProposition_7_10_conj_finZero_iff_false
  | exact _root_.helperForProposition_7_10_conj_finZero_iff_false (q := q)
  | solve | apply _root_.helperForProposition_7_10_conj_finZero_iff_false <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_conj_finZero_iff_false <;> assumption

#print axioms recovered_15

lemma recovered_16 (q : ℤ) :
    ((((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ))))) ↔ False) := by
  first
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_iff_false
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_iff_false (q := q)
  | solve | apply _root_.helperForProposition_7_10_targetBranch_finZero_iff_false <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetBranch_finZero_iff_false <;> assumption

#print axioms recovered_16

lemma recovered_17 (q : ℤ) :
    ((((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ))))) →
      ((0 : ENNReal) = 1)) := by
  first
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_implies_zero_eq_one
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_implies_zero_eq_one (q := q)
  | solve | apply _root_.helperForProposition_7_10_targetBranch_finZero_implies_zero_eq_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetBranch_finZero_implies_zero_eq_one <;> assumption

#print axioms recovered_17

lemma recovered_18 (q : ℤ) :
    ((((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ))))) ↔
      ((0 : ENNReal) = 1)) := by
  first
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_iff_zero_eq_one
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_iff_zero_eq_one (q := q)
  | solve | apply _root_.helperForProposition_7_10_targetBranch_finZero_iff_zero_eq_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetBranch_finZero_iff_zero_eq_one <;> assumption

#print axioms recovered_18

lemma recovered_19 (q : ℤ) :
    ¬ ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) := by
  first
  | exact _root_.helperForProposition_7_10_targetOpenGoal_finZero_false
  | exact _root_.helperForProposition_7_10_targetOpenGoal_finZero_false (q := q)
  | solve | apply _root_.helperForProposition_7_10_targetOpenGoal_finZero_false <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetOpenGoal_finZero_false <;> assumption

#print axioms recovered_19

lemma recovered_20 (q : ℤ) :
    ¬ ((((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) ∧
          ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))))) := by
  first
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_false_via_openGoal
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_false_via_openGoal (q := q)
  | solve | apply _root_.helperForProposition_7_10_targetBranch_finZero_false_via_openGoal <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetBranch_finZero_false_via_openGoal <;> assumption

#print axioms recovered_20

lemma recovered_21 (q : ℤ) :
    ¬ ((((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) ∧
          ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))))) := by
  first
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_false_via_zero_ne_one
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_false_via_zero_ne_one (q := q)
  | solve | apply _root_.helperForProposition_7_10_targetBranch_finZero_false_via_zero_ne_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetBranch_finZero_false_via_zero_ne_one <;> assumption

#print axioms recovered_21

lemma recovered_22 :
    ∃ q : ℤ,
      1 < q ∧
      ¬ (((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-((0 : ℕ) : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-((0 : ℕ) : ℤ))))) := by
  first
  | exact _root_.helperForProposition_7_10_exists_admissible_finZero_counterexample
  | solve | apply _root_.helperForProposition_7_10_exists_admissible_finZero_counterexample <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_exists_admissible_finZero_counterexample <;> assumption

#print axioms recovered_22

lemma recovered_23 :
    ¬ (∀ q : ℤ,
        1 < q →
          (((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
                (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
              ENNReal.ofReal ((q : ℝ) ^ (-((0 : ℕ) : ℤ)))) ∧
            ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
                (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
              ENNReal.ofReal ((q : ℝ) ^ (-((0 : ℕ) : ℤ)))))) := by
  first
  | exact _root_.helperForProposition_7_10_not_forall_q_gt_one_finZero
  | solve | apply _root_.helperForProposition_7_10_not_forall_q_gt_one_finZero <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_not_forall_q_gt_one_finZero <;> assumption

#print axioms recovered_23

lemma recovered_24 :
    ¬ ∃ q : ℤ,
      1 < q ∧
      (((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ))))) := by
  first
  | exact _root_.helperForProposition_7_10_no_admissible_q_for_targetBranch_finZero
  | solve | apply _root_.helperForProposition_7_10_no_admissible_q_for_targetBranch_finZero <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_no_admissible_q_for_targetBranch_finZero <;> assumption

#print axioms recovered_24

lemma recovered_25
    (q : ℤ) (hq : 1 < q) :
    ¬ (((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ))))) := by
  first
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_false_of_gt_one
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_false_of_gt_one (q := q) (hq := hq)
  | solve | apply _root_.helperForProposition_7_10_targetBranch_finZero_false_of_gt_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetBranch_finZero_false_of_gt_one <;> assumption

#print axioms recovered_25

lemma recovered_26 :
    ∀ q : ℤ, 1 < q →
      ¬ (((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) ∧
          ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ))))) := by
  first
  | exact _root_.helperForProposition_7_10_forall_gt_one_targetBranch_finZero_false
  | solve | apply _root_.helperForProposition_7_10_forall_gt_one_targetBranch_finZero_false <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_forall_gt_one_targetBranch_finZero_false <;> assumption

#print axioms recovered_26

lemma recovered_27
    (q : ℤ) (hq : 1 < q) :
    ¬ (∀ n : ℕ,
      (((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
            (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
            (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))))) := by
  first
  | exact _root_.helperForProposition_7_10_not_forall_n_targetConj_of_gt_one
  | exact _root_.helperForProposition_7_10_not_forall_n_targetConj_of_gt_one (q := q) (hq := hq)
  | solve | apply _root_.helperForProposition_7_10_not_forall_n_targetConj_of_gt_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_not_forall_n_targetConj_of_gt_one <;> assumption

#print axioms recovered_27

lemma recovered_28
    (hAll : ∀ n : ℕ, ∀ q : ℤ, 1 < q →
          (((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
                (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
              ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))) ∧
            ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
                (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
              ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))))) :
    (0 : ENNReal) = 1 := by
  first
  | exact _root_.helperForProposition_7_10_universal_currentEncoding_implies_zero_eq_one
  | exact _root_.helperForProposition_7_10_universal_currentEncoding_implies_zero_eq_one (hAll := hAll)
  | solve | apply _root_.helperForProposition_7_10_universal_currentEncoding_implies_zero_eq_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_universal_currentEncoding_implies_zero_eq_one <;> assumption

#print axioms recovered_28

lemma recovered_29 :
    ¬ (∀ n : ℕ, ∀ q : ℤ, 1 < q →
          (((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
                (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
              ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))) ∧
            ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
                (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
              ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))))) := by
  first
  | exact _root_.helperForProposition_7_10_universal_currentEncoding_false
  | solve | apply _root_.helperForProposition_7_10_universal_currentEncoding_false <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_universal_currentEncoding_false <;> assumption

#print axioms recovered_29

lemma recovered_30
    (n : ℕ) (q : ℤ) (hq : 1 < q) :
    (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
        (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
      ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ))) := by
  first
  | exact _root_.helperForProposition_7_10_volume_icc_eq_rhs
  | exact _root_.helperForProposition_7_10_volume_icc_eq_rhs (n := n) (q := q) (hq := hq)
  | solve | apply _root_.helperForProposition_7_10_volume_icc_eq_rhs <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_volume_icc_eq_rhs <;> assumption

#print axioms recovered_30

lemma recovered_31
    (n : ℕ) (q : ℤ) (hn : n ≠ 0) :
    (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
        (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
      (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
          (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) := by
  first
  | exact _root_.helperForProposition_7_10_volume_ioo_eq_volume_icc_of_ne_zero
  | exact _root_.helperForProposition_7_10_volume_ioo_eq_volume_icc_of_ne_zero (n := n) (q := q) (hn := hn)
  | solve | apply _root_.helperForProposition_7_10_volume_ioo_eq_volume_icc_of_ne_zero <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_volume_ioo_eq_volume_icc_of_ne_zero <;> assumption

#print axioms recovered_31

lemma recovered_32
    (n : ℕ) (q : ℤ) (hq : 1 < q) (hn : n ≠ 0) :
    (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
        (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
      ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ))) := by
  first
  | exact _root_.helperForProposition_7_10_volume_ioo_eq_rhs_of_ne_zero
  | exact _root_.helperForProposition_7_10_volume_ioo_eq_rhs_of_ne_zero (n := n) (q := q) (hq := hq) (hn := hn)
  | solve | apply _root_.helperForProposition_7_10_volume_ioo_eq_rhs_of_ne_zero <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_volume_ioo_eq_rhs_of_ne_zero <;> assumption

#print axioms recovered_32

lemma recovered_33
    (n : ℕ) (q : ℤ) (hq : 1 < q) (hn : n ≠ 0) :
    (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
        (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
      ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ))) ∧
      (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
          (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ))) := by
  first
  | exact _root_.helperForProposition_7_10_conj_of_ne_zero
  | exact _root_.helperForProposition_7_10_conj_of_ne_zero (n := n) (q := q) (hq := hq) (hn := hn)
  | solve | apply _root_.helperForProposition_7_10_conj_of_ne_zero <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_conj_of_ne_zero <;> assumption

#print axioms recovered_33

lemma recovered_34
    (q : ℤ) (hq : 1 < q)
    (hConj :
      (((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))))) :
    False := by
  first
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_contradiction_of_gt_one
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_contradiction_of_gt_one (q := q) (hq := hq) (hConj := hConj)
  | solve | apply _root_.helperForProposition_7_10_targetBranch_finZero_contradiction_of_gt_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetBranch_finZero_contradiction_of_gt_one <;> assumption

#print axioms recovered_34

lemma recovered_35
    (q : ℤ) (hq : 1 < q) :
    ((((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ))))) ↔ False) := by
  first
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_iff_false_of_gt_one
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_iff_false_of_gt_one (q := q) (hq := hq)
  | solve | apply _root_.helperForProposition_7_10_targetBranch_finZero_iff_false_of_gt_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetBranch_finZero_iff_false_of_gt_one <;> assumption

#print axioms recovered_35

lemma recovered_36
    (n : ℕ) (q : ℤ)
    (hConj :
      (((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
            (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
            (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))))) :
    n ≠ 0 := by
  first
  | exact _root_.helperForProposition_7_10_targetConj_implies_ne_zero
  | exact _root_.helperForProposition_7_10_targetConj_implies_ne_zero (n := n) (q := q) (hConj := hConj)
  | solve | apply _root_.helperForProposition_7_10_targetConj_implies_ne_zero <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetConj_implies_ne_zero <;> assumption

#print axioms recovered_36

lemma recovered_37
    (n : ℕ) (q : ℤ) (hq : 1 < q)
    (hConj :
      (((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
            (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
            (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))))) :
    n ≠ 0 := by
  first
  | exact _root_.helperForProposition_7_10_targetConj_implies_ne_zero_of_gt_one
  | exact _root_.helperForProposition_7_10_targetConj_implies_ne_zero_of_gt_one (n := n) (q := q) (hq := hq) (hConj := hConj)
  | solve | apply _root_.helperForProposition_7_10_targetConj_implies_ne_zero_of_gt_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetConj_implies_ne_zero_of_gt_one <;> assumption

#print axioms recovered_37

lemma recovered_38
    (n : ℕ) (q : ℤ) (hq : 1 < q)
    (hOpen :
      (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
          (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))) :
    n ≠ 0 := by
  first
  | exact _root_.helperForProposition_7_10_targetOpenEq_implies_ne_zero_of_gt_one
  | exact _root_.helperForProposition_7_10_targetOpenEq_implies_ne_zero_of_gt_one (n := n) (q := q) (hq := hq) (hOpen := hOpen)
  | solve | apply _root_.helperForProposition_7_10_targetOpenEq_implies_ne_zero_of_gt_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetOpenEq_implies_ne_zero_of_gt_one <;> assumption

#print axioms recovered_38

lemma recovered_39
    (n : ℕ) (q : ℤ) (hn : n = 0)
    (hConj :
      (((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
            (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
            (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))))) :
    False := by
  first
  | exact _root_.helperForProposition_7_10_targetConj_false_of_eq_zero
  | exact _root_.helperForProposition_7_10_targetConj_false_of_eq_zero (n := n) (q := q) (hn := hn) (hConj := hConj)
  | solve | apply _root_.helperForProposition_7_10_targetConj_false_of_eq_zero <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetConj_false_of_eq_zero <;> assumption

#print axioms recovered_39

lemma recovered_40
    (n : ℕ) (q : ℤ) (hq : 1 < q) :
    ((((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
          (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))) ∧
      ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
          (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ))))) ↔ n ≠ 0) := by
  first
  | exact _root_.helperForProposition_7_10_targetConj_iff_ne_zero_of_gt_one
  | exact _root_.helperForProposition_7_10_targetConj_iff_ne_zero_of_gt_one (n := n) (q := q) (hq := hq)
  | solve | apply _root_.helperForProposition_7_10_targetConj_iff_ne_zero_of_gt_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetConj_iff_ne_zero_of_gt_one <;> assumption

#print axioms recovered_40

lemma recovered_41
    (n : ℕ) (q : ℤ) (hq : 1 < q) (hn : n = 0)
    (hConj :
      (((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
            (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
            (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))))) :
    False := by
  first
  | exact _root_.helperForProposition_7_10_targetConj_false_of_eq_zero_of_gt_one
  | exact _root_.helperForProposition_7_10_targetConj_false_of_eq_zero_of_gt_one (n := n) (q := q) (hq := hq) (hn := hn) (hConj := hConj)
  | solve | apply _root_.helperForProposition_7_10_targetConj_false_of_eq_zero_of_gt_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetConj_false_of_eq_zero_of_gt_one <;> assumption

#print axioms recovered_41

lemma recovered_42
    (n : ℕ) (q : ℤ) (hq : 1 < q) (hn : n = 0) :
    ((((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
          (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))) ∧
      ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
          (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ))))) ↔ False) := by
  first
  | exact _root_.helperForProposition_7_10_targetConj_iff_false_of_eq_zero_of_gt_one
  | exact _root_.helperForProposition_7_10_targetConj_iff_false_of_eq_zero_of_gt_one (n := n) (q := q) (hq := hq) (hn := hn)
  | solve | apply _root_.helperForProposition_7_10_targetConj_iff_false_of_eq_zero_of_gt_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetConj_iff_false_of_eq_zero_of_gt_one <;> assumption

#print axioms recovered_42

lemma recovered_43
    (q : ℤ) (hq : 1 < q) :
    ¬ ((((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))))) := by
  first
  | exact _root_.helperForProposition_7_10_not_targetBranch_finZero_of_gt_one
  | exact _root_.helperForProposition_7_10_not_targetBranch_finZero_of_gt_one (q := q) (hq := hq)
  | solve | apply _root_.helperForProposition_7_10_not_targetBranch_finZero_of_gt_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_not_targetBranch_finZero_of_gt_one <;> assumption

#print axioms recovered_43

lemma recovered_44
    (q : ℤ) :
    (¬ ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ))))) ∧
      ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
          (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) := by
  first
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_openFalse_closedTrue
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_openFalse_closedTrue (q := q)
  | solve | apply _root_.helperForProposition_7_10_targetBranch_finZero_openFalse_closedTrue <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetBranch_finZero_openFalse_closedTrue <;> assumption

#print axioms recovered_44

lemma recovered_45
    (q : ℤ)
    (hConj :
      (((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))))) :
    q ≤ 1 := by
  first
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_implies_q_le_one
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_implies_q_le_one (q := q) (hConj := hConj)
  | solve | apply _root_.helperForProposition_7_10_targetBranch_finZero_implies_q_le_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetBranch_finZero_implies_q_le_one <;> assumption

#print axioms recovered_45

lemma recovered_46
    (q : ℤ)
    (hConj :
      (((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))))) :
    ¬ (1 < q) := by
  first
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_implies_not_gt_one
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_implies_not_gt_one (q := q) (hConj := hConj)
  | solve | apply _root_.helperForProposition_7_10_targetBranch_finZero_implies_not_gt_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetBranch_finZero_implies_not_gt_one <;> assumption

#print axioms recovered_46

lemma recovered_47
    (q : ℤ) (hq : 1 < q) :
    ¬ Nonempty
      ((((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))))) := by
  first
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_not_nonempty_of_gt_one
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_not_nonempty_of_gt_one (q := q) (hq := hq)
  | solve | apply _root_.helperForProposition_7_10_targetBranch_finZero_not_nonempty_of_gt_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetBranch_finZero_not_nonempty_of_gt_one <;> assumption

#print axioms recovered_47

lemma recovered_48
    (hAll :
      ∀ n (q : ℤ), 1 < q →
        (((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
              (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
            ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))) ∧
          ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
              (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
            ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))))) :
    False := by
  first
  | exact _root_.helperForProposition_7_10_forallTargetConj_false
  | exact _root_.helperForProposition_7_10_forallTargetConj_false (hAll := hAll)
  | solve | apply _root_.helperForProposition_7_10_forallTargetConj_false <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_forallTargetConj_false <;> assumption

#print axioms recovered_48

lemma recovered_49
    (q : ℤ) (hq : 1 < q) :
    IsEmpty
      ((((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Ioo (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ))
            (Set.Icc (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (q : ℝ)⁻¹)) =
          ENNReal.ofReal ((q : ℝ) ^ (-(0 : ℤ)))))) := by
  first
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_isEmpty_of_gt_one
  | exact _root_.helperForProposition_7_10_targetBranch_finZero_isEmpty_of_gt_one (q := q) (hq := hq)
  | solve | apply _root_.helperForProposition_7_10_targetBranch_finZero_isEmpty_of_gt_one <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_targetBranch_finZero_isEmpty_of_gt_one <;> assumption

#print axioms recovered_49

lemma recovered_50
    (n : ℕ) (q : ℤ) (hq : 1 < q) (hn : 0 < n) :
    (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
        (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
      ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ))) ∧
      (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
        (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ))) := by
  first
  | exact _root_.helperForProposition_7_10_conj_of_pos
  | exact _root_.helperForProposition_7_10_conj_of_pos (n := n) (q := q) (hq := hq) (hn := hn)
  | solve | apply _root_.helperForProposition_7_10_conj_of_pos <;> assumption
  | solve | symm; apply _root_.helperForProposition_7_10_conj_of_pos <;> assumption

#print axioms recovered_50

theorem recovered_51
    (n : ℕ) (q : ℤ) (hq : 1 < q) (hn : 0 < n) :
    (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
        (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
      ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ))) ∧
      (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
        (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ))) := by
  first
  | exact _root_.proposition_7_10
  | exact _root_.proposition_7_10 (n := n) (q := q) (hq := hq) (hn := hn)
  | solve | apply _root_.proposition_7_10 <;> assumption
  | solve | symm; apply _root_.proposition_7_10 <;> assumption

#print axioms recovered_51

theorem recovered_52
    (n : ℕ) (a b : Fin n → ℝ) (h : ∀ i, a i ≤ b i) :
    MeasurableSet (Set.Icc a b) ∧
      (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) (Set.Icc a b) =
        ENNReal.ofReal (∏ i, (b i - a i)) := by
  first
  | exact _root_.proposition_7_11
  | exact _root_.proposition_7_11 (n := n) (a := a) (b := b) (h := h)
  | solve | apply _root_.proposition_7_11 <;> assumption
  | solve | symm; apply _root_.proposition_7_11 <;> assumption

#print axioms recovered_52
end Section02
end Chap07



end Recovery_F_a0847079766fbbcb6a1cc2c1
