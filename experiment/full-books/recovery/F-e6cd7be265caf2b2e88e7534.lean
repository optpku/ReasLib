import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section05_part1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e6cd7be265caf2b2e88e7534



section Chap04
section Section05

open scoped Topology

/-  Definition 4.5.1 (Exponential function): for every real number x,
the exponential function is given by the power series
exp(x) := ∑' n : ℕ, x^n / n!. -/

noncomputable def recovered_0 (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ n / (n.factorial : ℝ)

/-  Definition 4.5.2 (Euler's number): Euler's number `e` is the real number
defined by `e := exp(1)`, with series expansion `e = ∑' n : ℕ, 1 / n!`. -/

example : @recovered_0 = @_root_.realExpSeries := rfl
#print axioms recovered_0

noncomputable def recovered_1 : ℝ :=
  Real.exp 1

/-  Definition 4.5.3 (Natural logarithm): the natural logarithm is the function
`log : (0, ∞) → ℝ`, also denoted `ln`, defined as the inverse of `exp : ℝ → (0, ∞)`. -/

example : @recovered_1 = @_root_.realEulerNumber := rfl
#print axioms recovered_1

noncomputable def recovered_2 : Set.Ioi (0 : ℝ) → ℝ :=
  fun x => Real.log x

/-  The restricted natural logarithm and exponential satisfy
`exp (naturalLog x) = x` for `x > 0` and `naturalLog (exp y) = y`. -/

example : @recovered_2 = @_root_.naturalLog := rfl
#print axioms recovered_2

theorem recovered_3 :
    (∀ x : Set.Ioi (0 : ℝ), Real.exp (naturalLog x) = x.1) ∧
    (∀ y : ℝ, naturalLog ⟨Real.exp y, Real.exp_pos y⟩ = y) := by
  first
  | exact _root_.naturalLog_inverse_exp
  | solve | apply _root_.naturalLog_inverse_exp <;> assumption

#print axioms recovered_3

lemma recovered_4 :
    Summable (fun n : ℕ => (1 : ℝ) / (n.factorial : ℝ)) := by
  first
  | exact _root_.summable_one_div_factorial
  | solve | apply _root_.summable_one_div_factorial <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    realEulerNumber = ∑' n : ℕ, (1 : ℝ) / (n.factorial : ℝ) := by
  first
  | exact _root_.realEulerNumber_eq_tsum
  | solve | apply _root_.realEulerNumber_eq_tsum <;> assumption

#print axioms recovered_5

lemma recovered_6 (x : ℝ) :
    Real.exp x = (Real.exp 1) ^ x := by
  first
  | exact _root_.helperForProposition_4_5_1_exp_eq_expOne_rpow
  | solve | apply _root_.helperForProposition_4_5_1_exp_eq_expOne_rpow <;> assumption

#print axioms recovered_6

lemma recovered_7 (x : ℝ) :
    (Real.exp 1) ^ x = realEulerNumber ^ x := by
  first
  | exact _root_.helperForProposition_4_5_1_realEulerNumber_rpow_rewrite
  | solve | apply _root_.helperForProposition_4_5_1_realEulerNumber_rpow_rewrite <;> assumption

#print axioms recovered_7

theorem recovered_8 :
    ∀ x : ℝ, Real.exp x = realEulerNumber ^ x := by
  first
  | exact _root_.real_exp_eq_eulerNumber_rpow
  | solve | apply _root_.real_exp_eq_eulerNumber_rpow <;> assumption

#print axioms recovered_8

theorem recovered_9 :
    (∀ x : ℝ, Summable (fun n : ℕ => |x ^ n / (n.factorial : ℝ)|)) ∧
    (∀ x : ℝ, Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ)) ∧
    (NormedSpace.expSeries ℝ ℝ).radius = ⊤ ∧
    AnalyticOn ℝ Real.exp Set.univ := by
  first
  | exact _root_.exp_basic_properties_part_a
  | solve | apply _root_.exp_basic_properties_part_a <;> assumption

#print axioms recovered_9

theorem recovered_10 :
    Differentiable ℝ Real.exp ∧ ∀ x : ℝ, deriv Real.exp x = Real.exp x := by
  first
  | exact _root_.exp_basic_properties_part_b
  | solve | apply _root_.exp_basic_properties_part_b <;> assumption

#print axioms recovered_10

theorem recovered_11 :
    Continuous Real.exp ∧
    ∀ a b : ℝ, (∫ x in a..b, Real.exp x) = Real.exp b - Real.exp a := by
  first
  | exact _root_.exp_basic_properties_part_c
  | solve | apply _root_.exp_basic_properties_part_c <;> assumption

#print axioms recovered_11

theorem recovered_12 :
    ∀ x y : ℝ, Real.exp (x + y) = Real.exp x * Real.exp y := by
  first
  | exact _root_.exp_basic_properties_part_d
  | solve | apply _root_.exp_basic_properties_part_d <;> assumption

#print axioms recovered_12

theorem recovered_13 :
    Real.exp 0 = 1 ∧ ∀ x : ℝ, Real.exp x > 0 ∧ Real.exp (-x) = 1 / Real.exp x := by
  first
  | exact _root_.exp_basic_properties_part_e
  | solve | apply _root_.exp_basic_properties_part_e <;> assumption

#print axioms recovered_13

theorem recovered_14 :
    StrictMono Real.exp ∧ ∀ x y : ℝ, y > x ↔ Real.exp y > Real.exp x := by
  first
  | exact _root_.exp_basic_properties_part_f
  | solve | apply _root_.exp_basic_properties_part_f <;> assumption

#print axioms recovered_14

lemma recovered_15 (x : ℝ) (_hx : 0 < x) :
    deriv Real.log x = 1 / x := by
  first
  | exact _root_.helperForTheorem_4_5_7_deriv_log_of_pos
  | solve | apply _root_.helperForTheorem_4_5_7_deriv_log_of_pos <;> assumption

#print axioms recovered_15

lemma recovered_16
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    0 < b := by
  first
  | exact _root_.helperForTheorem_4_5_7_rightEndpoint_pos
  | solve | apply _root_.helperForTheorem_4_5_7_rightEndpoint_pos <;> assumption

#print axioms recovered_16

lemma recovered_17
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    (∫ x in a..b, (1 / x)) = Real.log (b / a) := by
  first
  | exact _root_.helperForTheorem_4_5_7_integral_one_div_eq_log_div
  | solve | apply _root_.helperForTheorem_4_5_7_integral_one_div_eq_log_div <;> assumption

#print axioms recovered_17

lemma recovered_18
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    Real.log (b / a) = Real.log b - Real.log a := by
  first
  | exact _root_.helperForTheorem_4_5_7_log_div_eq_sub
  | solve | apply _root_.helperForTheorem_4_5_7_log_div_eq_sub <;> assumption

#print axioms recovered_18

theorem recovered_19 :
    (∀ x : ℝ, 0 < x → deriv Real.log x = 1 / x) ∧
    (∀ a b : ℝ, 0 < a → a < b → (∫ x in a..b, (1 / x)) = Real.log b - Real.log a) := by
  first
  | exact _root_.logarithm_properties_part_a
  | solve | apply _root_.logarithm_properties_part_a <;> assumption

#print axioms recovered_19

theorem recovered_20 :
    ∀ x y : ℝ, 0 < x → 0 < y → Real.log (x * y) = Real.log x + Real.log y := by
  first
  | exact _root_.logarithm_properties_part_b
  | solve | apply _root_.logarithm_properties_part_b <;> assumption

#print axioms recovered_20

lemma recovered_21 : Real.log 1 = 0 := by
  first
  | exact _root_.helperForTheorem_4_5_9_log_one
  | solve | apply _root_.helperForTheorem_4_5_9_log_one <;> assumption

#print axioms recovered_21

lemma recovered_22 (x : ℝ) :
    Real.log (1 / x) = -Real.log x := by
  first
  | exact _root_.helperForTheorem_4_5_9_log_one_div_eq_neg_log
  | solve | apply _root_.helperForTheorem_4_5_9_log_one_div_eq_neg_log <;> assumption

#print axioms recovered_22

lemma recovered_23 (x : ℝ) (_hx : 0 < x) :
    Real.log (1 / x) = -Real.log x := by
  first
  | exact _root_.helperForTheorem_4_5_9_log_one_div_eq_neg_log_of_pos
  | solve | apply _root_.helperForTheorem_4_5_9_log_one_div_eq_neg_log_of_pos <;> assumption

#print axioms recovered_23

theorem recovered_24 :
    Real.log 1 = 0 ∧ ∀ x : ℝ, 0 < x → Real.log (1 / x) = -Real.log x := by
  first
  | exact _root_.logarithm_properties_part_c
  | solve | apply _root_.logarithm_properties_part_c <;> assumption

#print axioms recovered_24

lemma recovered_25 {x y : ℝ} (hx : 0 < x) :
    x ^ y = Real.exp (y * Real.log x) := by
  first
  | exact _root_.helperForTheorem_4_5_10_rpow_def_of_pos
  | solve | apply _root_.helperForTheorem_4_5_10_rpow_def_of_pos <;> assumption

#print axioms recovered_25

lemma recovered_26 {x y : ℝ} (hx : 0 < x) :
    Real.log (x ^ y) = y * Real.log x := by
  first
  | exact _root_.helperForTheorem_4_5_10_log_rpow_of_pos
  | solve | apply _root_.helperForTheorem_4_5_10_log_rpow_of_pos <;> assumption

#print axioms recovered_26

theorem recovered_27 :
    ∀ x y : ℝ, 0 < x → Real.log (x ^ y) = y * Real.log x := by
  first
  | exact _root_.logarithm_properties_part_d
  | solve | apply _root_.logarithm_properties_part_d <;> assumption

#print axioms recovered_27

lemma recovered_28
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.log (1 - x) = -∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  first
  | exact _root_.helperForTheorem_4_5_11_log_one_sub_eq_neg_tsum_of_mem_Ioo_neg_one_one
  | solve | apply _root_.helperForTheorem_4_5_11_log_one_sub_eq_neg_tsum_of_mem_Ioo_neg_one_one <;> assumption

#print axioms recovered_28

lemma recovered_29 (x : ℝ) (n : ℕ) :
    ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1) =
      -((1 - x) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
  first
  | exact _root_.helperForTheorem_4_5_11_term_rewrite_center_one
  | solve | apply _root_.helperForTheorem_4_5_11_term_rewrite_center_one <;> assumption

#print axioms recovered_29

lemma recovered_30
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    (Real.log x = ∑' n : ℕ,
      ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1)) ∧
    Summable (fun n : ℕ =>
      ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1)) := by
  first
  | exact _root_.helperForTheorem_4_5_11_log_eq_and_summable_inside_radius
  | solve | apply _root_.helperForTheorem_4_5_11_log_eq_and_summable_inside_radius <;> assumption

#print axioms recovered_30

lemma recovered_31
    {x : ℝ} (hx : 1 < |x - 1|) :
    ¬Summable (fun n : ℕ =>
      ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1)) := by
  first
  | exact _root_.helperForTheorem_4_5_11_not_summable_outside_radius
  | solve | apply _root_.helperForTheorem_4_5_11_not_summable_outside_radius <;> assumption

#print axioms recovered_31

theorem recovered_32 :
    (∀ x : ℝ, x ∈ Set.Ioo (-1 : ℝ) 1 →
      Real.log (1 - x) =
        -∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) ∧
    AnalyticAt ℝ Real.log 1 ∧
    (∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 2 →
      Real.log x =
        ∑' n : ℕ,
          ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1)) ∧
    (∀ x : ℝ, |x - 1| < 1 →
      Summable
        (fun n : ℕ =>
          ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1))) ∧
    (∀ x : ℝ, 1 < |x - 1| →
      ¬Summable
        (fun n : ℕ =>
          ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1))) := by
  first
  | exact _root_.logarithm_properties_part_e
  | solve | apply _root_.logarithm_properties_part_e <;> assumption

#print axioms recovered_32

lemma recovered_33
    (n : ℕ) :
    |(-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)| = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  first
  | exact _root_.helperForProposition_4_5_2_abs_alternating_harmonic_term
  | solve | apply _root_.helperForProposition_4_5_2_abs_alternating_harmonic_term <;> assumption

#print axioms recovered_33

lemma recovered_34 :
    Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) →
      Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
  first
  | exact _root_.alt_harmonic_summable_imp_harmonic_summable
  | solve | apply _root_.alt_harmonic_summable_imp_harmonic_summable <;> assumption

#print axioms recovered_34

lemma recovered_35 :
    ¬ Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) := by
  first
  | exact _root_.not_summable_alt_harmonic
  | solve | apply _root_.not_summable_alt_harmonic <;> assumption

#print axioms recovered_35

lemma recovered_36 :
    (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) →
      ¬ Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) := by
  first
  | exact _root_.helperForProposition_4_5_2_target_conjunction_implies_not_summable
  | solve | apply _root_.helperForProposition_4_5_2_target_conjunction_implies_not_summable <;> assumption

#print axioms recovered_36

lemma recovered_37 :
    Real.log 2 ≠ (0 : ℝ) := by
  first
  | exact _root_.helperForProposition_4_5_2_log_two_ne_zero
  | solve | apply _root_.helperForProposition_4_5_2_log_two_ne_zero <;> assumption

#print axioms recovered_37

lemma recovered_38 :
    (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = 0 := by
  first
  | exact _root_.helperForProposition_4_5_2_tsum_eq_zero_unconditional
  | solve | apply _root_.helperForProposition_4_5_2_tsum_eq_zero_unconditional <;> assumption

#print axioms recovered_38

lemma recovered_39 :
    ¬ ((∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) := by
  first
  | exact _root_.helperForProposition_4_5_2_not_tsum_eq_log_two_unconditional
  | solve | apply _root_.helperForProposition_4_5_2_not_tsum_eq_log_two_unconditional <;> assumption

#print axioms recovered_39

lemma recovered_40 :
    (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) →
      Real.log 2 = 0 := by
  first
  | exact _root_.helperForProposition_4_5_2_target_conjunction_implies_log_two_eq_zero
  | solve | apply _root_.helperForProposition_4_5_2_target_conjunction_implies_log_two_eq_zero <;> assumption

#print axioms recovered_40

lemma recovered_41 :
    (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) → False := by
  first
  | exact _root_.helperForProposition_4_5_2_target_conjunction_implies_false_via_log_two
  | solve | apply _root_.helperForProposition_4_5_2_target_conjunction_implies_false_via_log_two <;> assumption

#print axioms recovered_41

lemma recovered_42 :
    ¬ (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) := by
  first
  | exact _root_.helperForProposition_4_5_2_not_target_conjunction_unconditional
  | solve | apply _root_.helperForProposition_4_5_2_not_target_conjunction_unconditional <;> assumption

#print axioms recovered_42

lemma recovered_43 :
    (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) →
      Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
  first
  | exact _root_.helperForProposition_4_5_2_target_conjunction_implies_summable_harmonic
  | solve | apply _root_.helperForProposition_4_5_2_target_conjunction_implies_summable_harmonic <;> assumption

#print axioms recovered_43

lemma recovered_44 :
    (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) → False := by
  first
  | exact _root_.helperForProposition_4_5_2_target_conjunction_implies_false_via_harmonic
  | solve | apply _root_.helperForProposition_4_5_2_target_conjunction_implies_false_via_harmonic <;> assumption

#print axioms recovered_44

lemma recovered_45 :
    ¬ (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) := by
  first
  | exact _root_.not_alt_harmonic_summable_and_tsum_log2
  | solve | apply _root_.not_alt_harmonic_summable_and_tsum_log2 <;> assumption

#print axioms recovered_45

lemma recovered_46 :
    (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) ↔ False := by
  first
  | exact _root_.helperForProposition_4_5_2_target_conjunction_iff_false
  | solve | apply _root_.helperForProposition_4_5_2_target_conjunction_iff_false <;> assumption

#print axioms recovered_46

lemma recovered_47 :
    (¬ Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ))) ∧
    ¬ ((∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) := by
  first
  | exact _root_.helperForProposition_4_5_2_unconditional_obstructions
  | solve | apply _root_.helperForProposition_4_5_2_unconditional_obstructions <;> assumption

#print axioms recovered_47

lemma recovered_48 :
    ∃ l : ℝ, Filter.Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ))
      Filter.atTop (nhds l) := by
  first
  | exact _root_.helperForProposition_4_5_2_partial_sums_tendsto_some_limit
  | solve | apply _root_.helperForProposition_4_5_2_partial_sums_tendsto_some_limit <;> assumption

#print axioms recovered_48

lemma recovered_49 :
    (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) →
      Filter.Tendsto
        (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (Real.log 2)) := by
  first
  | exact _root_.alt_harmonic_conj_imp_partial_sums_log2
  | solve | apply _root_.alt_harmonic_conj_imp_partial_sums_log2 <;> assumption

#print axioms recovered_49

lemma recovered_50
    {l₁ l₂ : ℝ}
    (h₁ : Filter.Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ))
      Filter.atTop (nhds l₁))
    (h₂ : Filter.Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ))
      Filter.atTop (nhds l₂)) :
    l₁ = l₂ := by
  first
  | exact _root_.helperForProposition_4_5_2_partial_sums_limit_unique
  | solve | apply _root_.helperForProposition_4_5_2_partial_sums_limit_unique <;> assumption

#print axioms recovered_50

lemma recovered_51
    (h : Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2)
    {l : ℝ}
    (hl : Filter.Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ))
      Filter.atTop (nhds l)) :
    l = Real.log 2 := by
  first
  | exact _root_.alt_harmonic_conj_forces_limit_log2
  | solve | apply _root_.alt_harmonic_conj_forces_limit_log2 <;> assumption

#print axioms recovered_51

theorem recovered_52 :
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ))
      Filter.atTop
      (nhds (Real.log 2)) := by
  first
  | exact _root_.alternating_harmonic_summable_and_tsum_eq_log_two
  | solve | apply _root_.alternating_harmonic_summable_and_tsum_eq_log_two <;> assumption

#print axioms recovered_52
end Section05
end Chap04



end Recovery_F_e6cd7be265caf2b2e88e7534
