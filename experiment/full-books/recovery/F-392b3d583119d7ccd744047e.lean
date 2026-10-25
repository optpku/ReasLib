import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section05_part2
import Analysis2_Tao_2022.Chap04.section05_part1
import ReasLib.Analysis.SpecialFunctions.ExponentialEquation
import ReasLib.Analysis.SpecialFunctions.FactorialSeries
import ReasLib.Analysis.SpecialFunctions.PolynomialExp
import ReasLib.Analysis.SpecialFunctions.Pow
import ReasLib.Analysis.SpecialFunctions.SmoothTransition
import ReasLib.NumberTheory.Rational.Denominator
import ReasLib.NumberTheory.Real.Exp
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_392b3d583119d7ccd744047e




section Chap04
section Section05

open scoped Topology

                                                                                             

lemma recovered_0
    (n k : ℕ) :
    (n + 1).factorial * 2 ^ k ≤ (n + (k + 1)).factorial := by
  have hpow : 2 ^ k ≤ (n + 2) ^ k := by
    exact Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))) k
  calc
    (n + 1).factorial * 2 ^ k ≤ (n + 1).factorial * (n + 2) ^ k :=
      Nat.mul_le_mul_left _ hpow
    _ ≤ (n + 1 + k).factorial := by
      simpa [Nat.add_assoc] using (Nat.factorial_mul_pow_le_factorial (m := n + 1) (n := k))
    _ = (n + (k + 1)).factorial := by
      simp [Nat.add_comm, Nat.add_left_comm]
#print axioms recovered_0
alias «helperForProposition_4_5_3_factorial_lower_bound_nat» := recovered_0

lemma recovered_1
    (n k : ℕ) :
    (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)
      ≤ ((1 : ℝ) / ((n + 1).factorial : ℝ)) * ((1 / 2 : ℝ) ^ k) := by
  first
  | exact _root_.Real.inv_factorial_add_le_geometric
  | exact _root_.Real.inv_factorial_add_le_geometric (n := n) (k := k)
  | solve | apply _root_.Real.inv_factorial_add_le_geometric <;> assumption
  | solve | symm; apply _root_.Real.inv_factorial_add_le_geometric <;> assumption

#print axioms recovered_1
alias «helperForProposition_4_5_3_term_le_geometric» := recovered_1

lemma recovered_2
    (n : ℕ) :
    Summable (fun k : ℕ => (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) := by
  have hgeom :
      Summable (fun k : ℕ => ((1 : ℝ) / ((n + 1).factorial : ℝ)) * ((1 / 2 : ℝ) ^ k)) := by
    exact summable_geometric_two.mul_left ((1 : ℝ) / ((n + 1).factorial : ℝ))
  have hNonneg :
      ∀ k : ℕ, 0 ≤ (1 : ℝ) / ((n + (k + 1)).factorial : ℝ) := by
    intro k
    positivity
  exact Summable.of_nonneg_of_le
    hNonneg
    (fun k => helperForProposition_4_5_3_term_le_geometric n k)
    hgeom
#print axioms recovered_2
alias «helperForProposition_4_5_3_summable_tail» := recovered_2

lemma recovered_3
    (n : ℕ) :
    (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ))
      ≤ (2 : ℝ) / ((n + 1).factorial : ℝ) := by
  first
  | exact _root_.Real.tsum_factorial_tail_le_two_div_factorial_succ
  | exact _root_.Real.tsum_factorial_tail_le_two_div_factorial_succ (n := n)
  | solve | apply _root_.Real.tsum_factorial_tail_le_two_div_factorial_succ <;> assumption
  | solve | symm; apply _root_.Real.tsum_factorial_tail_le_two_div_factorial_succ <;> assumption

#print axioms recovered_3
alias «helperForProposition_4_5_3_tsum_le_two_div_factorial_succ» := recovered_3

lemma recovered_4
    (n : ℕ) (hn : 3 ≤ n) :
    (2 : ℝ) / ((n + 1).factorial : ℝ) < (1 : ℝ) / (n.factorial : ℝ) := by
  first
  | exact _root_.Real.two_div_factorial_succ_lt_inv_factorial
  | exact _root_.Real.two_div_factorial_succ_lt_inv_factorial (n := n) (hn := hn)
  | solve | apply _root_.Real.two_div_factorial_succ_lt_inv_factorial <;> assumption
  | solve | symm; apply _root_.Real.two_div_factorial_succ_lt_inv_factorial <;> assumption

#print axioms recovered_4
alias «helperForProposition_4_5_3_two_div_factorial_succ_lt_inv_factorial» := recovered_4

theorem recovered_5
    (n : ℕ) (hn : 3 ≤ n) :
    0 < ∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ) ∧
      (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) < (1 : ℝ) / (n.factorial : ℝ) := by
  first
  | exact _root_.Real.factorial_tail_sum_pos_and_lt_inv_factorial
  | exact _root_.Real.factorial_tail_sum_pos_and_lt_inv_factorial (n := n) (hn := hn)
  | solve | apply _root_.Real.factorial_tail_sum_pos_and_lt_inv_factorial <;> assumption
  | solve | symm; apply _root_.Real.factorial_tail_sum_pos_and_lt_inv_factorial <;> assumption

#print axioms recovered_5
alias «factorial_tail_sum_pos_and_lt_inv_factorial» := recovered_5

lemma recovered_6
    (n : ℕ) :
    (∑' j : ℕ, (1 : ℝ) / (j.factorial : ℝ))
      = (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (j.factorial : ℝ))
          + ∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ) := by
  have hsplit := (Summable.sum_add_tsum_nat_add (n + 1) summable_one_div_factorial)
  have hsplit' :
      (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (j.factorial : ℝ))
        + ∑' k : ℕ, (1 : ℝ) / ((k + (n + 1)).factorial : ℝ)
        = ∑' j : ℕ, (1 : ℝ) / (j.factorial : ℝ) := by
    simpa using hsplit
  calc
    (∑' j : ℕ, (1 : ℝ) / (j.factorial : ℝ))
        = (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (j.factorial : ℝ))
            + ∑' k : ℕ, (1 : ℝ) / ((k + (n + 1)).factorial : ℝ) := hsplit'.symm
    _ = (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (j.factorial : ℝ))
            + ∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ) := by
          congr
          funext k
          have hk : k + (n + 1) = n + (k + 1) := by omega
          rw [hk]
#print axioms recovered_6
alias «helperForProposition_4_5_4_tsum_split_at_factorial_index» := recovered_6

lemma recovered_7
    (n : ℕ) :
    ∃ A : ℕ,
      (n.factorial : ℝ) * (∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (i.factorial : ℝ)) = (A : ℝ) := by
  first
  | exact _root_.Real.factorial_mul_sum_inv_factorial_isNatCast
  | exact _root_.Real.factorial_mul_sum_inv_factorial_isNatCast (n := n)
  | solve | apply _root_.Real.factorial_mul_sum_inv_factorial_isNatCast <;> assumption
  | solve | symm; apply _root_.Real.factorial_mul_sum_inv_factorial_isNatCast <;> assumption

#print axioms recovered_7
alias «helperForProposition_4_5_4_factorialScaledFinitePart_isNatCast» := recovered_7

lemma recovered_8
    (n : ℕ) (hn : 3 ≤ n) :
    0 < (n.factorial : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) ∧
      (n.factorial : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) < 1 := by
  first
  | exact _root_.Real.factorial_mul_tsum_tail_pos_and_lt_one
  | exact _root_.Real.factorial_mul_tsum_tail_pos_and_lt_one (n := n) (hn := hn)
  | solve | apply _root_.Real.factorial_mul_tsum_tail_pos_and_lt_one <;> assumption
  | solve | symm; apply _root_.Real.factorial_mul_tsum_tail_pos_and_lt_one <;> assumption

#print axioms recovered_8
alias «helperForProposition_4_5_4_factorialScaledTail_between_zero_one» := recovered_8

lemma recovered_9
    (z m : ℤ) :
    ¬ ((z : ℝ) < (m : ℝ) ∧ (m : ℝ) < ((z + 1 : ℤ) : ℝ)) := by
  intro h
  rcases h with ⟨hzm, hmz1⟩
  have hzmInt : z < m := by exact_mod_cast hzm
  have hmz1Int : m < z + 1 := by exact_mod_cast hmz1
  have hmle : m ≤ z := (Int.lt_add_one_iff).1 hmz1Int
  exact (not_lt_of_ge hmle) hzmInt
#print axioms recovered_9
alias «helperForProposition_4_5_4_noInt_between_consecutiveIntCasts» := recovered_9

theorem recovered_10
    (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ m : ℤ, (n.factorial : ℝ) * realEulerNumber = (m : ℝ) := by
  first
  | exact _root_.Real.factorial_mul_exp_one_not_integer
  | exact _root_.Real.factorial_mul_exp_one_not_integer (n := n) (hn := hn)
  | solve | apply _root_.Real.factorial_mul_exp_one_not_integer <;> assumption
  | solve | symm; apply _root_.Real.factorial_mul_exp_one_not_integer <;> assumption

#print axioms recovered_10
alias «factorial_mul_e_not_integer» := recovered_10

lemma recovered_11 :
    (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0) = expNegInvGlue := by
  first
  | exact _root_.expNegInvGlue.eq_cutoff
  | solve | apply _root_.expNegInvGlue.eq_cutoff <;> assumption
  | solve | symm; apply _root_.expNegInvGlue.eq_cutoff <;> assumption

#print axioms recovered_11
alias «helperForProposition_4_5_5_cutoff_eq_expNegInvGlue» := recovered_11

lemma recovered_12
    {f : ℝ → ℝ} (hcont : ContDiff ℝ ⊤ f) :
    AnalyticAt ℝ f 0 := (hcont.contDiffAt).analyticAt
#print axioms recovered_12
alias «helperForProposition_4_5_5_contDiffTop_implies_analyticAt_zero» := recovered_12

lemma recovered_13 :
    ¬ (let f : ℝ → ℝ := fun x => if 0 < x then Real.exp (-1 / x) else 0
      ContDiff ℝ ⊤ f ∧ (∀ k : ℕ, iteratedDeriv k f 0 = 0) ∧ ¬ AnalyticAt ℝ f 0) := by
  first
  | exact _root_.helperForProposition_4_5_5_target_conjunction_inconsistent
  | solve | apply _root_.helperForProposition_4_5_5_target_conjunction_inconsistent <;> assumption
  | solve | symm; apply _root_.helperForProposition_4_5_5_target_conjunction_inconsistent <;> assumption

#print axioms recovered_13
alias «helperForProposition_4_5_5_target_conjunction_inconsistent» := recovered_13

lemma recovered_14 :
    ∀ k : ℕ,
      Set.EqOn
        (iteratedDeriv k (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0))
        (fun _ => (0 : ℝ))
        (Set.Iio (0 : ℝ)) := by
  first
  | exact _root_.Real.iteratedDeriv_exp_cutoff_zero_on_Iio
  | solve | apply _root_.Real.iteratedDeriv_exp_cutoff_zero_on_Iio <;> assumption
  | solve | symm; apply _root_.Real.iteratedDeriv_exp_cutoff_zero_on_Iio <;> assumption

#print axioms recovered_14
alias «helperForProposition_4_5_5_iteratedDeriv_zero_on_Iio» := recovered_14

lemma recovered_15
    (hcont : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0)) :
    ∀ k : ℕ,
      iteratedDeriv k (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0) 0 = 0 := by
  first
  | exact _root_.Real.iteratedDeriv_exp_cutoff_zero_at_zero
  | exact _root_.Real.iteratedDeriv_exp_cutoff_zero_at_zero (hcont := hcont)
  | solve | apply _root_.Real.iteratedDeriv_exp_cutoff_zero_at_zero <;> assumption
  | solve | symm; apply _root_.Real.iteratedDeriv_exp_cutoff_zero_at_zero <;> assumption

#print axioms recovered_15
alias «helperForProposition_4_5_5_iteratedDeriv_zero_at_zero» := recovered_15

lemma recovered_16 :
    ¬ AnalyticAt ℝ (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0) 0 := by
  have hf : (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0) = expNegInvGlue :=
    helperForProposition_4_5_5_cutoff_eq_expNegInvGlue
  intro hAnalytic
  rcases AnalyticAt.eventually_eq_zero_or_eventually_ne_zero hAnalytic with hZero | hNonzero
  · have hZeroRight :
        ∀ᶠ z in 𝓝[>] (0 : ℝ),
          (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0) z = 0 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hZero
    have hNonzeroRight :
        ∀ᶠ z in 𝓝[>] (0 : ℝ),
          (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0) z ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hpos : 0 < (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0) z := by
        rw [hf]
        exact expNegInvGlue.pos_of_pos hz
      exact ne_of_gt hpos
    have hFalse : ∀ᶠ z in 𝓝[>] (0 : ℝ), False := by
      filter_upwards [hZeroRight, hNonzeroRight] with z hz0 hzn0
      exact hzn0 hz0
    have hEmpty : (∅ : Set ℝ) ∈ 𝓝[>] (0 : ℝ) := by
      simpa [Filter.eventually_iff] using hFalse
    have hBot : (𝓝[>] (0 : ℝ)) = ⊥ := (Filter.empty_mem_iff_bot).1 hEmpty
    have hNeBot : (𝓝[>] (0 : ℝ)).NeBot :=
      nhdsWithin_Ioi_neBot (a := (0 : ℝ)) (b := (0 : ℝ)) le_rfl
    exact hNeBot.ne hBot
  · have hSubset : Set.Iio (0 : ℝ) ⊆ ({(0 : ℝ)}ᶜ) := by
      intro z hz
      exact Set.mem_compl_singleton_iff.mpr (ne_of_lt hz)
    have hNonzeroLeft :
        ∀ᶠ z in 𝓝[<] (0 : ℝ),
          (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0) z ≠ 0 :=
      Filter.Eventually.filter_mono (nhdsWithin_mono (0 : ℝ) hSubset) hNonzero
    have hZeroLeft :
        ∀ᶠ z in 𝓝[<] (0 : ℝ),
          (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0) z = 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hzle : z ≤ 0 := le_of_lt hz
      have hznot : ¬ 0 < z := not_lt.mpr hzle
      simp [hznot]
    have hFalse : ∀ᶠ z in 𝓝[<] (0 : ℝ), False := by
      filter_upwards [hZeroLeft, hNonzeroLeft] with z hz0 hzn0
      exact hzn0 hz0
    have hEmpty : (∅ : Set ℝ) ∈ 𝓝[<] (0 : ℝ) := by
      simpa [Filter.eventually_iff] using hFalse
    have hBot : (𝓝[<] (0 : ℝ)) = ⊥ := (Filter.empty_mem_iff_bot).1 hEmpty
    have hNeBot : (𝓝[<] (0 : ℝ)).NeBot :=
      nhdsWithin_Iio_neBot (a := (0 : ℝ)) (b := (0 : ℝ)) le_rfl
    exact hNeBot.ne hBot
#print axioms recovered_16
alias «helperForProposition_4_5_5_not_analytic_at_zero» := recovered_16

theorem recovered_17 :
    let f : ℝ → ℝ := fun x => if 0 < x then Real.exp (-1 / x) else 0
    ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ (∀ k : ℕ, iteratedDeriv k f 0 = 0) ∧ ¬ AnalyticAt ℝ f 0 := by
  first
  | exact _root_.Real.exp_cutoff_smooth_flat_not_analytic
  | solve | apply _root_.Real.exp_cutoff_smooth_flat_not_analytic <;> assumption
  | solve | symm; apply _root_.Real.exp_cutoff_smooth_flat_not_analytic <;> assumption

#print axioms recovered_17
alias «flat_exp_cutoff_smooth_all_derivs_zero_not_analytic_at_zero» := recovered_17

lemma recovered_18
    {f : ℝ → ℝ}
    (hf_analytic : AnalyticOn ℝ f Set.univ) :
    Differentiable ℝ f := by
  simpa [differentiableOn_univ] using hf_analytic.differentiableOn
#print axioms recovered_18
alias «helperForProposition_4_5_6_differentiable_of_analyticOn_univ» := recovered_18

lemma recovered_19
    {f : ℝ → ℝ}
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hf_diff : Differentiable ℝ f)
    (hf_deriv : ∀ x : ℝ, deriv f x = f x) :
    ∀ x : ℝ, deriv (fun y : ℝ => Real.log (f y)) x = 1 := by
  first
  | exact _root_.Real.deriv_log_eq_one_of_deriv_eq_self
  | exact _root_.Real.deriv_log_eq_one_of_deriv_eq_self (f := f) (hf_pos := hf_pos) (hf_diff := hf_diff) (hf_deriv := hf_deriv)
  | solve | apply _root_.Real.deriv_log_eq_one_of_deriv_eq_self <;> assumption
  | solve | symm; apply _root_.Real.deriv_log_eq_one_of_deriv_eq_self <;> assumption

#print axioms recovered_19
alias «helperForProposition_4_5_6_deriv_log_eq_one» := recovered_19

lemma recovered_20
    {f : ℝ → ℝ}
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hf_diff : Differentiable ℝ f)
    (hf_deriv : ∀ x : ℝ, deriv f x = f x) :
    ∀ x : ℝ, Real.log (f x) - x = Real.log (f 0) := by
  first
  | exact _root_.Real.log_sub_id_eq_log_zero_of_deriv_eq_self
  | exact _root_.Real.log_sub_id_eq_log_zero_of_deriv_eq_self (f := f) (hf_pos := hf_pos) (hf_diff := hf_diff) (hf_deriv := hf_deriv)
  | solve | apply _root_.Real.log_sub_id_eq_log_zero_of_deriv_eq_self <;> assumption
  | solve | symm; apply _root_.Real.log_sub_id_eq_log_zero_of_deriv_eq_self <;> assumption

#print axioms recovered_20
alias «helperForProposition_4_5_6_log_sub_id_constant» := recovered_20

lemma recovered_21
    {f : ℝ → ℝ}
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hlog_const : ∀ x : ℝ, Real.log (f x) - x = Real.log (f 0)) :
    ∀ x : ℝ, f x = f 0 * Real.exp x := by
  first
  | exact _root_.Real.eq_mul_exp_of_log_sub_id_eq
  | exact _root_.Real.eq_mul_exp_of_log_sub_id_eq (f := f) (hf_pos := hf_pos) (hlog_const := hlog_const)
  | solve | apply _root_.Real.eq_mul_exp_of_log_sub_id_eq <;> assumption
  | solve | symm; apply _root_.Real.eq_mul_exp_of_log_sub_id_eq <;> assumption

#print axioms recovered_21
alias «helperForProposition_4_5_6_exp_form» := recovered_21

theorem recovered_22
    {f : ℝ → ℝ}
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hf_analytic : AnalyticOn ℝ f Set.univ)
    (hf_deriv : ∀ x : ℝ, deriv f x = f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, f x = C * Real.exp x := by
  first
  | exact _root_.Real.analytic_deriv_eq_self_exists_pos_const_mul_exp
  | exact _root_.Real.analytic_deriv_eq_self_exists_pos_const_mul_exp (f := f) (hf_pos := hf_pos) (hf_analytic := hf_analytic) (hf_deriv := hf_deriv)
  | solve | apply _root_.Real.analytic_deriv_eq_self_exists_pos_const_mul_exp <;> assumption
  | solve | symm; apply _root_.Real.analytic_deriv_eq_self_exists_pos_const_mul_exp <;> assumption

#print axioms recovered_22
alias «analytic_deriv_eq_self_exists_pos_const_mul_exp» := recovered_22

theorem recovered_23
    (m : ℕ) (hm : 1 ≤ m) :
    Filter.Tendsto (fun x : ℝ => Real.exp x / x ^ m) Filter.atTop Filter.atTop := by
  first
  | exact _root_.exp_div_pow_tendsto_atTop
  | exact _root_.exp_div_pow_tendsto_atTop (m := m) (hm := hm)
  | solve | apply _root_.exp_div_pow_tendsto_atTop <;> assumption
  | solve | symm; apply _root_.exp_div_pow_tendsto_atTop <;> assumption

#print axioms recovered_23
alias «exp_div_pow_tendsto_atTop» := recovered_23

lemma recovered_24
    (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    let Q : Polynomial ℝ := P.comp (Polynomial.C (1 / c) * Polynomial.X)
    Q.eval (c * x) = P.eval x := by
  let Q : Polynomial ℝ := P.comp (Polynomial.C (1 / c) * Polynomial.X)
  calc
    Q.eval (c * x)
        = P.eval (Polynomial.eval (c * x) (Polynomial.C (1 / c) * Polynomial.X)) := by
            simp [Q, Polynomial.eval_comp]
    _ = P.eval ((1 / c) * (c * x)) := by
          simp [Polynomial.eval_mul]
    _ = P.eval x := by
          congr 1
          field_simp [hc.ne']
#print axioms recovered_24
alias «helperForProposition_4_5_8_scaledEval_rewrite» := recovered_24

lemma recovered_25
    (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ => P.eval x / Real.exp (c * x)) Filter.atTop (nhds 0) := by
  first
  | exact _root_.Polynomial.tendsto_div_exp_mul_atTop
  | exact _root_.Polynomial.tendsto_div_exp_mul_atTop (P := P) (c := c) (hc := hc)
  | solve | apply _root_.Polynomial.tendsto_div_exp_mul_atTop <;> assumption
  | solve | symm; apply _root_.Polynomial.tendsto_div_exp_mul_atTop <;> assumption

#print axioms recovered_25
alias «helperForProposition_4_5_8_tendsto_div_exp_mul_atTop» := recovered_25

lemma recovered_26
    (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, |P.eval x| < Real.exp (c * x) := by
  first
  | exact _root_.Polynomial.eventually_abs_lt_exp_mul
  | exact _root_.Polynomial.eventually_abs_lt_exp_mul (P := P) (c := c) (hc := hc)
  | solve | apply _root_.Polynomial.eventually_abs_lt_exp_mul <;> assumption
  | solve | symm; apply _root_.Polynomial.eventually_abs_lt_exp_mul <;> assumption

#print axioms recovered_26
alias «helperForProposition_4_5_8_eventually_abs_lt_exp_mul» := recovered_26

lemma recovered_27
    {R : ℝ → Prop} (hR : ∀ᶠ x : ℝ in Filter.atTop, R x) :
    ∃ N : ℝ, ∀ x : ℝ, x > N → R x := by
  rcases (Filter.eventually_atTop.mp hR) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro x hx
  exact hN x (le_of_lt hx)
#print axioms recovered_27
alias «helperForProposition_4_5_8_eventually_atTop_to_threshold» := recovered_27

theorem recovered_28
    (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℝ, ∀ x : ℝ, x > N → Real.exp (c * x) > |P.eval x| := by
  first
  | exact _root_.Polynomial.exp_mul_gt_abs_eventually
  | exact _root_.Polynomial.exp_mul_gt_abs_eventually (P := P) (c := c) (hc := hc)
  | solve | apply _root_.Polynomial.exp_mul_gt_abs_eventually <;> assumption
  | solve | symm; apply _root_.Polynomial.exp_mul_gt_abs_eventually <;> assumption

#print axioms recovered_28
alias «exp_mul_gt_abs_polynomial_eventually» := recovered_28

lemma recovered_29 :
    Continuous (fun p : Set.Ioi (0 : ℝ) × ℝ => ((p.1 : Set.Ioi (0 : ℝ)) : ℝ)) := by
  exact continuous_subtype_val.comp continuous_fst
#print axioms recovered_29
alias «helperForProposition_4_5_9_continuous_baseCoordinate» := recovered_29

lemma recovered_30 :
    ∀ p : Set.Ioi (0 : ℝ) × ℝ, ((p.1 : ℝ) ≠ 0 ∨ 0 < p.2) := by
  intro p
  exact Or.inl (ne_of_gt p.1.property)
#print axioms recovered_30
alias «helperForProposition_4_5_9_rpow_sideCondition» := recovered_30

theorem recovered_31 :
    Continuous (fun p : Set.Ioi (0 : ℝ) × ℝ => ((p.1 : ℝ) ^ p.2)) := by
  first
  | exact _root_.Real.continuous_rpow_Ioi_prod
  | solve | apply _root_.Real.continuous_rpow_Ioi_prod <;> assumption
  | solve | symm; apply _root_.Real.continuous_rpow_Ioi_prod <;> assumption

#print axioms recovered_31
alias «positive_rpow_map_continuous_on_Ioi_prod» := recovered_31

lemma recovered_32
    (q : ℚ) :
    q.den ∣ Nat.factorial (max 3 q.den) := by
  refine Nat.dvd_factorial ?_ ?_
  · exact Nat.pos_of_ne_zero q.den_nz
  · exact Nat.le_max_right 3 q.den
#print axioms recovered_32
alias «helperForTheorem_4_5_12_factorialDenominator_dvd_factorialMax» := recovered_32

lemma recovered_33
    (q : ℚ) :
    ∃ m : ℤ, (((max 3 q.den).factorial : ℝ) * (q : ℝ)) = (m : ℝ) := by
  let n : ℕ := (max 3 q.den).factorial
  have hden_dvd : q.den ∣ n := by
    change q.den ∣ Nat.factorial (max 3 q.den)
    exact helperForTheorem_4_5_12_factorialDenominator_dvd_factorialMax q
  rcases hden_dvd with ⟨k, hk⟩
  refine ⟨(Int.ofNat k) * q.num, ?_⟩
  have hqden_ne : (q.den : ℝ) ≠ 0 := by
    exact_mod_cast q.den_nz
  have hk_real : (n : ℝ) / (q.den : ℝ) = (k : ℝ) := by
    calc
      (n : ℝ) / (q.den : ℝ) = ((q.den * k : ℕ) : ℝ) / (q.den : ℝ) := by simpa [hk]
      _ = ((q.den : ℝ) * (k : ℝ)) / (q.den : ℝ) := by norm_num
      _ = (k : ℝ) := by field_simp [hqden_ne]
  calc
    (((max 3 q.den).factorial : ℝ) * (q : ℝ))
        = (n : ℝ) * ((q.num : ℝ) / (q.den : ℝ)) := by simp [n, Rat.cast_def]
    _ = ((n : ℝ) / (q.den : ℝ)) * (q.num : ℝ) := by ring_nf
    _ = (k : ℝ) * (q.num : ℝ) := by rw [hk_real]
    _ = (((Int.ofNat k) * q.num : ℤ) : ℝ) := by norm_num
#print axioms recovered_33
alias «helperForTheorem_4_5_12_factorialScaledRat_isIntCast» := recovered_33

lemma recovered_34
    (q : ℚ) :
    Real.exp 1 ≠ (q : ℝ) := by
  intro hq
  rcases helperForTheorem_4_5_12_factorialScaledRat_isIntCast q with ⟨m, hm⟩
  have hIntWitness :
      ∃ z : ℤ, (((max 3 q.den).factorial : ℝ) * realEulerNumber) = (z : ℝ) := by
    refine ⟨m, ?_⟩
    calc
      (((max 3 q.den).factorial : ℝ) * realEulerNumber)
          = (((max 3 q.den).factorial : ℝ) * Real.exp 1) := by simp [realEulerNumber]
      _ = (((max 3 q.den).factorial : ℝ) * (q : ℝ)) := by rw [hq]
      _ = (m : ℝ) := hm
  exact (factorial_mul_e_not_integer (max 3 q.den) (Nat.le_max_left 3 q.den)) hIntWitness
#print axioms recovered_34
alias «helperForTheorem_4_5_12_exp_one_ne_ratCast» := recovered_34

theorem recovered_35 :
    Irrational (Real.exp 1) := by
  first
  | exact _root_.Real.irrational_exp_one
  | solve | apply _root_.Real.irrational_exp_one <;> assumption
  | solve | symm; apply _root_.Real.irrational_exp_one <;> assumption

#print axioms recovered_35
alias «realEulerNumber_irrational» := recovered_35

theorem recovered_36 :
    AnalyticOn ℝ Real.log (Set.Ioi (0 : ℝ)) := by
  first
  | exact _root_.analyticOn_log
  | solve | apply _root_.analyticOn_log <;> assumption
  | solve | symm; apply _root_.analyticOn_log <;> assumption

#print axioms recovered_36
alias «logarithm_real_analytic_on_Ioi» := recovered_36
end Section05
end Chap04



end Recovery_F_392b3d583119d7ccd744047e
