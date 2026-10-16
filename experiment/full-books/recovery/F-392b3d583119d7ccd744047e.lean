import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section05_part2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_392b3d583119d7ccd744047e




section Chap04
section Section05

open scoped Topology

/-  Helper for Proposition 4.5.3: factorial tail denominator dominates a geometric factor. -/

lemma recovered_0
    (n k : ℕ) :
    (n + 1).factorial * 2 ^ k ≤ (n + (k + 1)).factorial := by
  first
  | exact _root_.helperForProposition_4_5_3_factorial_lower_bound_nat
  | solve | apply _root_.helperForProposition_4_5_3_factorial_lower_bound_nat <;> assumption

#print axioms recovered_0

lemma recovered_1
    (n k : ℕ) :
    (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)
      ≤ ((1 : ℝ) / ((n + 1).factorial : ℝ)) * ((1 / 2 : ℝ) ^ k) := by
  first
  | exact _root_.helperForProposition_4_5_3_term_le_geometric
  | solve | apply _root_.helperForProposition_4_5_3_term_le_geometric <;> assumption

#print axioms recovered_1

lemma recovered_2
    (n : ℕ) :
    Summable (fun k : ℕ => (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) := by
  first
  | exact _root_.helperForProposition_4_5_3_summable_tail
  | solve | apply _root_.helperForProposition_4_5_3_summable_tail <;> assumption

#print axioms recovered_2

lemma recovered_3
    (n : ℕ) :
    (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ))
      ≤ (2 : ℝ) / ((n + 1).factorial : ℝ) := by
  first
  | exact _root_.helperForProposition_4_5_3_tsum_le_two_div_factorial_succ
  | solve | apply _root_.helperForProposition_4_5_3_tsum_le_two_div_factorial_succ <;> assumption

#print axioms recovered_3

lemma recovered_4
    (n : ℕ) (hn : 3 ≤ n) :
    (2 : ℝ) / ((n + 1).factorial : ℝ) < (1 : ℝ) / (n.factorial : ℝ) := by
  first
  | exact _root_.helperForProposition_4_5_3_two_div_factorial_succ_lt_inv_factorial
  | solve | apply _root_.helperForProposition_4_5_3_two_div_factorial_succ_lt_inv_factorial <;> assumption

#print axioms recovered_4

theorem recovered_5
    (n : ℕ) (hn : 3 ≤ n) :
    0 < ∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ) ∧
      (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) < (1 : ℝ) / (n.factorial : ℝ) := by
  first
  | exact _root_.factorial_tail_sum_pos_and_lt_inv_factorial
  | solve | apply _root_.factorial_tail_sum_pos_and_lt_inv_factorial <;> assumption

#print axioms recovered_5

lemma recovered_6
    (n : ℕ) :
    (∑' j : ℕ, (1 : ℝ) / (j.factorial : ℝ))
      = (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (j.factorial : ℝ))
          + ∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ) := by
  first
  | exact _root_.helperForProposition_4_5_4_tsum_split_at_factorial_index
  | solve | apply _root_.helperForProposition_4_5_4_tsum_split_at_factorial_index <;> assumption

#print axioms recovered_6

lemma recovered_7
    (n : ℕ) :
    ∃ A : ℕ,
      (n.factorial : ℝ) * (∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (i.factorial : ℝ)) = (A : ℝ) := by
  first
  | exact _root_.helperForProposition_4_5_4_factorialScaledFinitePart_isNatCast
  | solve | apply _root_.helperForProposition_4_5_4_factorialScaledFinitePart_isNatCast <;> assumption

#print axioms recovered_7

lemma recovered_8
    (n : ℕ) (hn : 3 ≤ n) :
    0 < (n.factorial : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) ∧
      (n.factorial : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) < 1 := by
  first
  | exact _root_.helperForProposition_4_5_4_factorialScaledTail_between_zero_one
  | solve | apply _root_.helperForProposition_4_5_4_factorialScaledTail_between_zero_one <;> assumption

#print axioms recovered_8

lemma recovered_9
    (z m : ℤ) :
    ¬ ((z : ℝ) < (m : ℝ) ∧ (m : ℝ) < ((z + 1 : ℤ) : ℝ)) := by
  first
  | exact _root_.helperForProposition_4_5_4_noInt_between_consecutiveIntCasts
  | solve | apply _root_.helperForProposition_4_5_4_noInt_between_consecutiveIntCasts <;> assumption

#print axioms recovered_9

theorem recovered_10
    (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ m : ℤ, (n.factorial : ℝ) * realEulerNumber = (m : ℝ) := by
  first
  | exact _root_.factorial_mul_e_not_integer
  | solve | apply _root_.factorial_mul_e_not_integer <;> assumption

#print axioms recovered_10

lemma recovered_11 :
    (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0) = expNegInvGlue := by
  first
  | exact _root_.helperForProposition_4_5_5_cutoff_eq_expNegInvGlue
  | solve | apply _root_.helperForProposition_4_5_5_cutoff_eq_expNegInvGlue <;> assumption

#print axioms recovered_11

lemma recovered_12
    {f : ℝ → ℝ} (hcont : ContDiff ℝ ⊤ f) :
    AnalyticAt ℝ f 0 := by
  first
  | exact _root_.helperForProposition_4_5_5_contDiffTop_implies_analyticAt_zero
  | solve | apply _root_.helperForProposition_4_5_5_contDiffTop_implies_analyticAt_zero <;> assumption

#print axioms recovered_12

lemma recovered_13 :
    ¬ (let f : ℝ → ℝ := fun x => if 0 < x then Real.exp (-1 / x) else 0
      ContDiff ℝ ⊤ f ∧ (∀ k : ℕ, iteratedDeriv k f 0 = 0) ∧ ¬ AnalyticAt ℝ f 0) := by
  first
  | exact _root_.helperForProposition_4_5_5_target_conjunction_inconsistent
  | solve | apply _root_.helperForProposition_4_5_5_target_conjunction_inconsistent <;> assumption

#print axioms recovered_13

lemma recovered_14 :
    ∀ k : ℕ,
      Set.EqOn
        (iteratedDeriv k (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0))
        (fun _ => (0 : ℝ))
        (Set.Iio (0 : ℝ)) := by
  first
  | exact _root_.helperForProposition_4_5_5_iteratedDeriv_zero_on_Iio
  | solve | apply _root_.helperForProposition_4_5_5_iteratedDeriv_zero_on_Iio <;> assumption

#print axioms recovered_14

lemma recovered_15
    (hcont : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0)) :
    ∀ k : ℕ,
      iteratedDeriv k (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0) 0 = 0 := by
  first
  | exact _root_.helperForProposition_4_5_5_iteratedDeriv_zero_at_zero
  | solve | apply _root_.helperForProposition_4_5_5_iteratedDeriv_zero_at_zero <;> assumption

#print axioms recovered_15

lemma recovered_16 :
    ¬ AnalyticAt ℝ (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0) 0 := by
  first
  | exact _root_.helperForProposition_4_5_5_not_analytic_at_zero
  | solve | apply _root_.helperForProposition_4_5_5_not_analytic_at_zero <;> assumption

#print axioms recovered_16

theorem recovered_17 :
    let f : ℝ → ℝ := fun x => if 0 < x then Real.exp (-1 / x) else 0
    ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ (∀ k : ℕ, iteratedDeriv k f 0 = 0) ∧ ¬ AnalyticAt ℝ f 0 := by
  first
  | exact _root_.flat_exp_cutoff_smooth_all_derivs_zero_not_analytic_at_zero
  | solve | apply _root_.flat_exp_cutoff_smooth_all_derivs_zero_not_analytic_at_zero <;> assumption

#print axioms recovered_17

lemma recovered_18
    {f : ℝ → ℝ}
    (hf_analytic : AnalyticOn ℝ f Set.univ) :
    Differentiable ℝ f := by
  first
  | exact _root_.helperForProposition_4_5_6_differentiable_of_analyticOn_univ
  | solve | apply _root_.helperForProposition_4_5_6_differentiable_of_analyticOn_univ <;> assumption

#print axioms recovered_18

lemma recovered_19
    {f : ℝ → ℝ}
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hf_diff : Differentiable ℝ f)
    (hf_deriv : ∀ x : ℝ, deriv f x = f x) :
    ∀ x : ℝ, deriv (fun y : ℝ => Real.log (f y)) x = 1 := by
  first
  | exact _root_.helperForProposition_4_5_6_deriv_log_eq_one
  | solve | apply _root_.helperForProposition_4_5_6_deriv_log_eq_one <;> assumption

#print axioms recovered_19

lemma recovered_20
    {f : ℝ → ℝ}
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hf_diff : Differentiable ℝ f)
    (hf_deriv : ∀ x : ℝ, deriv f x = f x) :
    ∀ x : ℝ, Real.log (f x) - x = Real.log (f 0) := by
  first
  | exact _root_.helperForProposition_4_5_6_log_sub_id_constant
  | solve | apply _root_.helperForProposition_4_5_6_log_sub_id_constant <;> assumption

#print axioms recovered_20

lemma recovered_21
    {f : ℝ → ℝ}
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hlog_const : ∀ x : ℝ, Real.log (f x) - x = Real.log (f 0)) :
    ∀ x : ℝ, f x = f 0 * Real.exp x := by
  first
  | exact _root_.helperForProposition_4_5_6_exp_form
  | solve | apply _root_.helperForProposition_4_5_6_exp_form <;> assumption

#print axioms recovered_21

theorem recovered_22
    {f : ℝ → ℝ}
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hf_analytic : AnalyticOn ℝ f Set.univ)
    (hf_deriv : ∀ x : ℝ, deriv f x = f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, f x = C * Real.exp x := by
  first
  | exact _root_.analytic_deriv_eq_self_exists_pos_const_mul_exp
  | solve | apply _root_.analytic_deriv_eq_self_exists_pos_const_mul_exp <;> assumption

#print axioms recovered_22

theorem recovered_23
    (m : ℕ) (hm : 1 ≤ m) :
    Filter.Tendsto (fun x : ℝ => Real.exp x / x ^ m) Filter.atTop Filter.atTop := by
  first
  | exact _root_.exp_div_pow_tendsto_atTop
  | solve | apply _root_.exp_div_pow_tendsto_atTop <;> assumption

#print axioms recovered_23

lemma recovered_24
    (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    let Q : Polynomial ℝ := P.comp (Polynomial.C (1 / c) * Polynomial.X)
    Q.eval (c * x) = P.eval x := by
  first
  | exact _root_.helperForProposition_4_5_8_scaledEval_rewrite
  | solve | apply _root_.helperForProposition_4_5_8_scaledEval_rewrite <;> assumption

#print axioms recovered_24

lemma recovered_25
    (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ => P.eval x / Real.exp (c * x)) Filter.atTop (nhds 0) := by
  first
  | exact _root_.helperForProposition_4_5_8_tendsto_div_exp_mul_atTop
  | solve | apply _root_.helperForProposition_4_5_8_tendsto_div_exp_mul_atTop <;> assumption

#print axioms recovered_25

lemma recovered_26
    (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, |P.eval x| < Real.exp (c * x) := by
  first
  | exact _root_.helperForProposition_4_5_8_eventually_abs_lt_exp_mul
  | solve | apply _root_.helperForProposition_4_5_8_eventually_abs_lt_exp_mul <;> assumption

#print axioms recovered_26

lemma recovered_27
    {R : ℝ → Prop} (hR : ∀ᶠ x : ℝ in Filter.atTop, R x) :
    ∃ N : ℝ, ∀ x : ℝ, x > N → R x := by
  first
  | exact _root_.helperForProposition_4_5_8_eventually_atTop_to_threshold
  | solve | apply _root_.helperForProposition_4_5_8_eventually_atTop_to_threshold <;> assumption

#print axioms recovered_27

theorem recovered_28
    (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℝ, ∀ x : ℝ, x > N → Real.exp (c * x) > |P.eval x| := by
  first
  | exact _root_.exp_mul_gt_abs_polynomial_eventually
  | solve | apply _root_.exp_mul_gt_abs_polynomial_eventually <;> assumption

#print axioms recovered_28

lemma recovered_29 :
    Continuous (fun p : Set.Ioi (0 : ℝ) × ℝ => ((p.1 : Set.Ioi (0 : ℝ)) : ℝ)) := by
  first
  | exact _root_.helperForProposition_4_5_9_continuous_baseCoordinate
  | solve | apply _root_.helperForProposition_4_5_9_continuous_baseCoordinate <;> assumption

#print axioms recovered_29

lemma recovered_30 :
    ∀ p : Set.Ioi (0 : ℝ) × ℝ, ((p.1 : ℝ) ≠ 0 ∨ 0 < p.2) := by
  first
  | exact _root_.helperForProposition_4_5_9_rpow_sideCondition
  | solve | apply _root_.helperForProposition_4_5_9_rpow_sideCondition <;> assumption

#print axioms recovered_30

theorem recovered_31 :
    Continuous (fun p : Set.Ioi (0 : ℝ) × ℝ => ((p.1 : ℝ) ^ p.2)) := by
  first
  | exact _root_.positive_rpow_map_continuous_on_Ioi_prod
  | solve | apply _root_.positive_rpow_map_continuous_on_Ioi_prod <;> assumption

#print axioms recovered_31

lemma recovered_32
    (q : ℚ) :
    q.den ∣ Nat.factorial (max 3 q.den) := by
  first
  | exact _root_.helperForTheorem_4_5_12_factorialDenominator_dvd_factorialMax
  | solve | apply _root_.helperForTheorem_4_5_12_factorialDenominator_dvd_factorialMax <;> assumption

#print axioms recovered_32

lemma recovered_33
    (q : ℚ) :
    ∃ m : ℤ, (((max 3 q.den).factorial : ℝ) * (q : ℝ)) = (m : ℝ) := by
  first
  | exact _root_.helperForTheorem_4_5_12_factorialScaledRat_isIntCast
  | solve | apply _root_.helperForTheorem_4_5_12_factorialScaledRat_isIntCast <;> assumption

#print axioms recovered_33

lemma recovered_34
    (q : ℚ) :
    Real.exp 1 ≠ (q : ℝ) := by
  first
  | exact _root_.helperForTheorem_4_5_12_exp_one_ne_ratCast
  | solve | apply _root_.helperForTheorem_4_5_12_exp_one_ne_ratCast <;> assumption

#print axioms recovered_34

theorem recovered_35 :
    Irrational (Real.exp 1) := by
  first
  | exact _root_.realEulerNumber_irrational
  | solve | apply _root_.realEulerNumber_irrational <;> assumption

#print axioms recovered_35

theorem recovered_36 :
    AnalyticOn ℝ Real.log (Set.Ioi (0 : ℝ)) := by
  first
  | exact _root_.logarithm_real_analytic_on_Ioi
  | solve | apply _root_.logarithm_real_analytic_on_Ioi <;> assumption

#print axioms recovered_36
end Section05
end Chap04



end Recovery_F_392b3d583119d7ccd744047e
