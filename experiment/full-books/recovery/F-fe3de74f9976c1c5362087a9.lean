import Lean
import Mathlib
import Analysis2_Tao_2022.Chap07.section02_part2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fe3de74f9976c1c5362087a9




open scoped BigOperators

section Chap07
section Section02

/-  Helper for Proposition 7.2: thickening each side of a closed box by `ε` gives
an explicit upper bound for `boxOuterMeasure`. -/

lemma recovered_0
    {d : ℕ} (a b : Fin (d + 1) → ℝ) (h : ∀ i, a i ≤ b i)
    {ε : ℝ} (hε : 0 < ε) :
    boxOuterMeasure (d + 1) (Set.Icc a b) ≤
      ENNReal.ofReal (∏ i : Fin (d + 1), ((b i - a i) + 2 * ε)) := by
  first
  | exact _root_.helperForProposition_7_2_closedBox_outer_le_thickened
  | solve | apply _root_.helperForProposition_7_2_closedBox_outer_le_thickened <;> assumption

#print axioms recovered_0

lemma recovered_1
    {d : ℕ} (a b : Fin (d + 1) → ℝ) (h : ∀ i, a i ≤ b i) :
    boxOuterMeasure (d + 1) (Set.Icc a b) ≤
      ENNReal.ofReal (∏ i : Fin (d + 1), (b i - a i)) := by
  first
  | exact _root_.helperForProposition_7_2_closedBox_outer_le_volume
  | solve | apply _root_.helperForProposition_7_2_closedBox_outer_le_volume <;> assumption

#print axioms recovered_1

theorem recovered_2
    (n : ℕ) (_hn : 0 < n) (a b : Fin n → ℝ) (h : ∀ i, a i ≤ b i) :
    boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i)) := by
  first
  | exact _root_.proposition_7_2
  | solve | apply _root_.proposition_7_2 <;> assumption

#print axioms recovered_2

lemma recovered_3 (a b : Fin 0 → ℝ) : ¬ a < b := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_not_lt
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_not_lt <;> assumption

#print axioms recovered_3

lemma recovered_4 (a b : Fin 0 → ℝ) :
    (Set.Ioo a b : Set (Fin 0 → ℝ)) = ∅ := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_Ioo_eq_empty
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_Ioo_eq_empty <;> assumption

#print axioms recovered_4

lemma recovered_5 (a b : Fin 0 → ℝ) :
    (boxOuterMeasure 0) (Set.Ioo a b) = (0 : ENNReal) := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_outer_eq_zero
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_outer_eq_zero <;> assumption

#print axioms recovered_5

lemma recovered_6 (a b : Fin 0 → ℝ) :
    ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) = (1 : ENNReal) := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_rhs_eq_one
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_rhs_eq_one <;> assumption

#print axioms recovered_6

lemma recovered_7 (a b : Fin 0 → ℝ) :
    (boxOuterMeasure 0) (Set.Ioo a b) < ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_outer_lt_rhs
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_outer_lt_rhs <;> assumption

#print axioms recovered_7

lemma recovered_8 (a b : Fin 0 → ℝ) :
    ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) -
      (boxOuterMeasure 0) (Set.Ioo a b) = (1 : ENNReal) := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_rhs_sub_outer_eq_one
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_rhs_sub_outer_eq_one <;> assumption

#print axioms recovered_8

lemma recovered_9 (a b : Fin 0 → ℝ) :
    ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) ≠ (0 : ENNReal) := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_rhs_ne_zero
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_rhs_ne_zero <;> assumption

#print axioms recovered_9

lemma recovered_10 (a b : Fin 0 → ℝ) :
    ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) ↔
      (ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) = (0 : ENNReal)) := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_targetEq_iff_rhs_eq_zero
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_targetEq_iff_rhs_eq_zero <;> assumption

#print axioms recovered_10

lemma recovered_11 (a b : Fin 0 → ℝ) :
    (boxOuterMeasure 0) (Set.Ioo a b) ≠ ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_formula_false
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_formula_false <;> assumption

#print axioms recovered_11

lemma recovered_12 :
    ∃ a b : Fin 0 → ℝ,
      (∀ i : Fin 0, a i ≤ b i) ∧
      ((boxOuterMeasure 0) (Set.Ioo a b) ≠ ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_counterexample
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_counterexample <;> assumption

#print axioms recovered_12

lemma recovered_13
    (a b : Fin 0 → ℝ)
    (hEq : (boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_eq_implies_false
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_eq_implies_false <;> assumption

#print axioms recovered_13

lemma recovered_14 (a b : Fin 0 → ℝ) :
    ∀ i : Fin 0, a i ≤ b i := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_le_vacuous
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_le_vacuous <;> assumption

#print axioms recovered_14

lemma recovered_15 (a b : Fin 0 → ℝ) :
    (∀ i : Fin 0, a i ≤ b i) ↔ True := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_le_iff_true
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_le_iff_true <;> assumption

#print axioms recovered_15

lemma recovered_16 :
    ¬ (∀ a b : Fin 0 → ℝ, (∀ i : Fin 0, a i ≤ b i) →
      (boxOuterMeasure 0 (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i)))) := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_forallAB_formula_false
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_forallAB_formula_false <;> assumption

#print axioms recovered_16

lemma recovered_17
    (hAll : ∀ n (a b : Fin n → ℝ), (∀ i, a i ≤ b i) →
      boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    (0 : ENNReal) = 1 := by
  first
  | exact _root_.helperForTheorem_7_2_global_formula_implies_zero_eq_one
  | solve | apply _root_.helperForTheorem_7_2_global_formula_implies_zero_eq_one <;> assumption

#print axioms recovered_17

lemma recovered_18 :
    ¬ (∀ n (a b : Fin n → ℝ), (∀ i, a i ≤ b i) →
      boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) := by
  first
  | exact _root_.helperForTheorem_7_2_global_formula_false
  | solve | apply _root_.helperForTheorem_7_2_global_formula_false <;> assumption

#print axioms recovered_18

lemma recovered_19
    {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    ENNReal.ofReal (∏ i, (a i - a i)) = 0 := by
  first
  | exact _root_.helperForTheorem_7_2_positiveDim_selfSub_prod_eq_zero
  | solve | apply _root_.helperForTheorem_7_2_positiveDim_selfSub_prod_eq_zero <;> assumption

#print axioms recovered_19

lemma recovered_20
    {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    boxOuterMeasure n ({x} : Set (Fin n → ℝ)) = 0 := by
  first
  | exact _root_.helperForTheorem_7_2_positiveDim_singleton_outer_eq_zero
  | solve | apply _root_.helperForTheorem_7_2_positiveDim_singleton_outer_eq_zero <;> assumption

#print axioms recovered_20

lemma recovered_21
    {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ) :
    boxOuterMeasure n (({a} : Set (Fin n → ℝ)) ∪ ({b} : Set (Fin n → ℝ))) = 0 := by
  first
  | exact _root_.helperForTheorem_7_2_positiveDim_endpoints_outer_eq_zero
  | solve | apply _root_.helperForTheorem_7_2_positiveDim_endpoints_outer_eq_zero <;> assumption

#print axioms recovered_21

lemma recovered_22
    {n : ℕ} (a b : Fin n → ℝ) :
    Set.Icc a b ⊆ Set.Ioo a b ∪ (({a} : Set (Fin n → ℝ)) ∪ ({b} : Set (Fin n → ℝ))) := by
  first
  | exact _root_.helperForTheorem_7_2_Icc_subset_Ioo_union_endpoints
  | solve | apply _root_.helperForTheorem_7_2_Icc_subset_Ioo_union_endpoints <;> assumption

#print axioms recovered_22

lemma recovered_23
    {n : ℕ} (a b : Fin n → ℝ) :
    boxOuterMeasure n (Set.Ioo a b) ≤ boxOuterMeasure n (Set.Icc a b) := by
  first
  | exact _root_.helperForTheorem_7_2_outer_Ioo_le_outer_Icc
  | solve | apply _root_.helperForTheorem_7_2_outer_Ioo_le_outer_Icc <;> assumption

#print axioms recovered_23

lemma recovered_24
    {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ) :
    boxOuterMeasure n (Set.Ioo a b) = boxOuterMeasure n (Set.Icc a b) := by
  first
  | exact _root_.helperForTheorem_7_2_positiveDim_outer_Ioo_eq_outer_Icc
  | solve | apply _root_.helperForTheorem_7_2_positiveDim_outer_Ioo_eq_outer_Icc <;> assumption

#print axioms recovered_24

lemma recovered_25
    {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ) (h : ∀ i, a i ≤ b i) :
    boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i)) := by
  first
  | exact _root_.helperForTheorem_7_2_positiveDim_openBox_eq
  | solve | apply _root_.helperForTheorem_7_2_positiveDim_openBox_eq <;> assumption

#print axioms recovered_25

lemma recovered_26 (a b : Fin 0 → ℝ) :
    ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) ↔
      ((0 : ENNReal) = 1) := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_targetEq_iff_zero_eq_one
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_targetEq_iff_zero_eq_one <;> assumption

#print axioms recovered_26

lemma recovered_27 (a b : Fin 0 → ℝ) :
    ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) ↔ False := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_targetEq_iff_false
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_targetEq_iff_false <;> assumption

#print axioms recovered_27

lemma recovered_28 (a b : Fin 0 → ℝ)
    (hEq : (boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) :
    (0 : ENNReal) = 1 := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_targetEq_implies_zero_eq_one
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_targetEq_implies_zero_eq_one <;> assumption

#print axioms recovered_28

lemma recovered_29
    (a b : Fin 0 → ℝ)
    (hEq : (boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_targetEq_implies_false_via_sub
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_targetEq_implies_false_via_sub <;> assumption

#print axioms recovered_29

lemma recovered_30 (a b : Fin 0 → ℝ) :
    ¬ ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_targetEq_not
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_targetEq_not <;> assumption

#print axioms recovered_30

lemma recovered_31
    (a b : Fin 0 → ℝ) :
    ¬ ((∀ i : Fin 0, a i ≤ b i) →
      ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i)))) := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_hypothesis_does_not_rescue_target
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_hypothesis_does_not_rescue_target <;> assumption

#print axioms recovered_31

lemma recovered_32
    (a b : Fin 0 → ℝ)
    (hLe : ∀ i : Fin 0, a i ≤ b i)
    (hEq : (boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_le_and_targetEq_implies_false
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_le_and_targetEq_implies_false <;> assumption

#print axioms recovered_32

lemma recovered_33
    (a b : Fin 0 → ℝ) (h : ∀ i : Fin 0, a i ≤ b i) :
    ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) ↔ False := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_targetEq_iff_false_of_le
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_targetEq_iff_false_of_le <;> assumption

#print axioms recovered_33

lemma recovered_34
    (a b : Fin 0 → ℝ) (h : ∀ i : Fin 0, a i ≤ b i) :
    ¬ ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_targetEq_not_of_le
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_targetEq_not_of_le <;> assumption

#print axioms recovered_34

lemma recovered_35
    (a b : Fin 0 → ℝ) :
    ((∀ i : Fin 0, a i ≤ b i) ∧
      ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i)))) ↔
      False := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_le_and_targetEq_iff_false
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_le_and_targetEq_iff_false <;> assumption

#print axioms recovered_35

lemma recovered_36 :
    ¬ ∃ a b : Fin 0 → ℝ,
      (∀ i : Fin 0, a i ≤ b i) ∧
      ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_no_box_satisfies_hypothesis_and_targetEq
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_no_box_satisfies_hypothesis_and_targetEq <;> assumption

#print axioms recovered_36

lemma recovered_37
    (a b : Fin 0 → ℝ) :
    ¬ ∃ _h : ∀ i : Fin 0, a i ≤ b i,
      ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_no_hypothesis_witness_for_targetEq
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_no_hypothesis_witness_for_targetEq <;> assumption

#print axioms recovered_37

lemma recovered_38
    (a b : Fin 0 → ℝ)
    (h : ∀ i : Fin 0, a i ≤ b i)
    (hNoWitness :
      ¬ ∃ _h' : ∀ i : Fin 0, a i ≤ b i,
        ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i)))) :
    ¬ ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_not_targetEq_of_noWitness
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_not_targetEq_of_noWitness <;> assumption

#print axioms recovered_38

lemma recovered_39
    (hAll : ∀ n (a b : Fin n → ℝ), (∀ i, a i ≤ b i) →
      boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForTheorem_7_2_universal_target_statement_implies_false
  | solve | apply _root_.helperForTheorem_7_2_universal_target_statement_implies_false <;> assumption

#print axioms recovered_39

lemma recovered_40
    (a b : Fin 0 → ℝ)
    (hEq : (boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) :
    (1 : ENNReal) = 0 := by
  first
  | exact _root_.helperForTheorem_7_2_zeroDim_targetEq_implies_one_eq_zero
  | solve | apply _root_.helperForTheorem_7_2_zeroDim_targetEq_implies_one_eq_zero <;> assumption

#print axioms recovered_40

lemma recovered_41 :
    ¬ (∀ n (a b : Fin n → ℝ), (∀ i, a i ≤ b i) →
      boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) := by
  first
  | exact _root_.helperForTheorem_7_2_universal_target_statement_not
  | solve | apply _root_.helperForTheorem_7_2_universal_target_statement_not <;> assumption

#print axioms recovered_41

lemma recovered_42
    {n : ℕ} (hn : n = 0) (a b : Fin n → ℝ) (h : ∀ i, a i ≤ b i) :
    ¬ (boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) := by
  first
  | exact _root_.helperForTheorem_7_2_targetEq_not_of_eq_zero_dim
  | solve | apply _root_.helperForTheorem_7_2_targetEq_not_of_eq_zero_dim <;> assumption

#print axioms recovered_42

lemma recovered_43
    {n : ℕ} (hn : ¬ 0 < n) (a b : Fin n → ℝ) :
    boxOuterMeasure n (Set.Ioo a b) < ENNReal.ofReal (∏ i, (b i - a i)) := by
  first
  | exact _root_.helperForTheorem_7_2_targetLt_of_not_pos_dim
  | solve | apply _root_.helperForTheorem_7_2_targetLt_of_not_pos_dim <;> assumption

#print axioms recovered_43

lemma recovered_44
    {n : ℕ} (hn : ¬ 0 < n) (a b : Fin n → ℝ) :
    ENNReal.ofReal (∏ i, (b i - a i)) - boxOuterMeasure n (Set.Ioo a b) = (1 : ENNReal) := by
  first
  | exact _root_.helperForTheorem_7_2_target_rhs_sub_outer_eq_one_of_not_pos_dim
  | solve | apply _root_.helperForTheorem_7_2_target_rhs_sub_outer_eq_one_of_not_pos_dim <;> assumption

#print axioms recovered_44

lemma recovered_45
    {n : ℕ} (hn : ¬ 0 < n) (a b : Fin n → ℝ) :
    ENNReal.ofReal (∏ i, (b i - a i)) - boxOuterMeasure n (Set.Ioo a b) ≠ 0 := by
  first
  | exact _root_.helperForTheorem_7_2_target_rhs_sub_outer_ne_zero_of_not_pos_dim
  | solve | apply _root_.helperForTheorem_7_2_target_rhs_sub_outer_ne_zero_of_not_pos_dim <;> assumption

#print axioms recovered_45

lemma recovered_46
    {n : ℕ} (hn : ¬ 0 < n) (a b : Fin n → ℝ)
    (hEq : boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    False := by
  first
  | exact _root_.helperForTheorem_7_2_targetEq_implies_false_of_not_pos_dim_via_sub
  | solve | apply _root_.helperForTheorem_7_2_targetEq_implies_false_of_not_pos_dim_via_sub <;> assumption

#print axioms recovered_46

lemma recovered_47
    {n : ℕ} (hn : ¬ 0 < n) (a b : Fin n → ℝ) (h : ∀ i, a i ≤ b i) :
    ¬ (boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) := by
  first
  | exact _root_.helperForTheorem_7_2_targetEq_not_of_not_pos_dim
  | solve | apply _root_.helperForTheorem_7_2_targetEq_not_of_not_pos_dim <;> assumption

#print axioms recovered_47

lemma recovered_48
    {n : ℕ} (hn : ¬ 0 < n) (a b : Fin n → ℝ) :
    ((∀ i, a i ≤ b i) ∧
      (boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i)))) ↔ False := by
  first
  | exact _root_.helperForTheorem_7_2_not_pos_dim_le_and_targetEq_iff_false
  | solve | apply _root_.helperForTheorem_7_2_not_pos_dim_le_and_targetEq_iff_false <;> assumption

#print axioms recovered_48

lemma recovered_49
    {n : ℕ} (hn : ¬ 0 < n) (a b : Fin n → ℝ) :
    ¬ ∃ _h : ∀ i, a i ≤ b i,
      (boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) := by
  first
  | exact _root_.helperForTheorem_7_2_not_pos_dim_no_hypothesis_witness_for_targetEq
  | solve | apply _root_.helperForTheorem_7_2_not_pos_dim_no_hypothesis_witness_for_targetEq <;> assumption

#print axioms recovered_49

lemma recovered_50
    {n : ℕ} (a b : Fin n → ℝ) (h : ∀ i, a i ≤ b i) :
    (boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) ↔ 0 < n := by
  first
  | exact _root_.helperForTheorem_7_2_targetEq_iff_pos_dim
  | solve | apply _root_.helperForTheorem_7_2_targetEq_iff_pos_dim <;> assumption

#print axioms recovered_50

lemma recovered_51
    {n : ℕ} (hn : ¬ 0 < n) (a b : Fin n → ℝ) (h : ∀ i, a i ≤ b i) :
    (boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) ↔ False := by
  first
  | exact _root_.helperForTheorem_7_2_targetEq_iff_false_of_not_pos_dim
  | solve | apply _root_.helperForTheorem_7_2_targetEq_iff_false_of_not_pos_dim <;> assumption

#print axioms recovered_51

lemma recovered_52
    {n : ℕ} (hn : ¬ 0 < n) : n = 0 := by
  first
  | exact _root_.helperForTheorem_7_2_dim_eq_zero_of_not_pos
  | solve | apply _root_.helperForTheorem_7_2_dim_eq_zero_of_not_pos <;> assumption

#print axioms recovered_52

theorem recovered_53
    (n : ℕ) (a b : Fin n → ℝ) (hn : 0 < n) (h : ∀ i, a i ≤ b i) :
    boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i)) := by
  first
  | exact _root_.boxOuterMeasure_openBox_eq_posDim
  | solve | apply _root_.boxOuterMeasure_openBox_eq_posDim <;> assumption

#print axioms recovered_53

theorem recovered_54
    (n : ℕ) (a b : Fin n → ℝ) (hn : 0 < n) (h : ∀ i, a i ≤ b i) :
    boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i)) := by
  first
  | exact _root_.boxOuterMeasure_openBox_eq
  | solve | apply _root_.boxOuterMeasure_openBox_eq <;> assumption

#print axioms recovered_54

attribute [local instance] Classical.propDecidable

noncomputable def recovered_55 (s : Set ℝ) : ENNReal :=
  if hIoo : ∃ p : ℝ × ℝ, s = Set.Ioo p.1 p.2 then
    let p := Classical.choose hIoo
    ENNReal.ofReal (p.2 - p.1)
  else
    ⊤

/-  The interval-length function sends the empty set to zero. -/

example : @recovered_55 = @_root_.intervalLength := rfl
#print axioms recovered_55

lemma recovered_56 : intervalLength (∅ : Set ℝ) = 0 := by
  first
  | exact _root_.intervalLength_empty
  | solve | apply _root_.intervalLength_empty <;> assumption

#print axioms recovered_56

noncomputable def recovered_57 : MeasureTheory.OuterMeasure ℝ :=
  MeasureTheory.OuterMeasure.ofFunction intervalLength intervalLength_empty

/-  Helper for Proposition 7.3: the outer measure induced by Lebesgue volume on `ℝ`
is pointwise bounded above by `intervalLength`. -/

example : @recovered_57 = @_root_.oneDimensionalOuterMeasure := rfl
#print axioms recovered_57

lemma recovered_58
    (s : Set ℝ) :
    ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure s) ≤ intervalLength s := by
  first
  | exact _root_.helperForProposition_7_3_volume_le_intervalLength
  | solve | apply _root_.helperForProposition_7_3_volume_le_intervalLength <;> assumption

#print axioms recovered_58

lemma recovered_59 :
    ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) ≤ oneDimensionalOuterMeasure := by
  first
  | exact _root_.helperForProposition_7_3_volumeOuter_le_oneDimOuter
  | solve | apply _root_.helperForProposition_7_3_volumeOuter_le_oneDimOuter <;> assumption

#print axioms recovered_59

lemma recovered_60 :
    ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.univ : Set ℝ) = ⊤ := by
  first
  | exact _root_.helperForProposition_7_3_volumeOuter_univ
  | solve | apply _root_.helperForProposition_7_3_volumeOuter_univ <;> assumption

#print axioms recovered_60

theorem recovered_61 :
    oneDimensionalOuterMeasure (Set.univ : Set ℝ) = ⊤ := by
  first
  | exact _root_.proposition_7_3
  | solve | apply _root_.proposition_7_3 <;> assumption

#print axioms recovered_61

lemma recovered_62
    (a b : ℝ) :
    intervalLength (Set.Ioo a b) = ENNReal.ofReal (b - a) := by
  first
  | exact _root_.helperForProposition_7_4_intervalLength_Ioo
  | solve | apply _root_.helperForProposition_7_4_intervalLength_Ioo <;> assumption

#print axioms recovered_62

lemma recovered_63
    (x ε : ℝ) (hε : 0 < ε) :
    oneDimensionalOuterMeasure ({x} : Set ℝ) ≤ ENNReal.ofReal ε := by
  first
  | exact _root_.helperForProposition_7_4_singleton_outer_le_of_pos
  | solve | apply _root_.helperForProposition_7_4_singleton_outer_le_of_pos <;> assumption

#print axioms recovered_63

lemma recovered_64
    (x : ℝ) :
    oneDimensionalOuterMeasure ({x} : Set ℝ) = 0 := by
  first
  | exact _root_.helperForProposition_7_4_singleton_outer_eq_zero
  | solve | apply _root_.helperForProposition_7_4_singleton_outer_eq_zero <;> assumption

#print axioms recovered_64

lemma recovered_65
    (A : Set ℝ) (hA : A.Countable) :
    oneDimensionalOuterMeasure A = 0 := by
  first
  | exact _root_.helperForProposition_7_4_countable_outer_eq_zero
  | solve | apply _root_.helperForProposition_7_4_countable_outer_eq_zero <;> assumption

#print axioms recovered_65

theorem recovered_66 :
    (∀ A : Set ℝ, A.Countable → oneDimensionalOuterMeasure A = 0) ∧
      oneDimensionalOuterMeasure (Set.range ((↑) : ℚ → ℝ)) = 0 := by
  first
  | exact _root_.proposition_7_4
  | solve | apply _root_.proposition_7_4 <;> assumption

#print axioms recovered_66
end Section02
end Chap07



end Recovery_F_fe3de74f9976c1c5362087a9
