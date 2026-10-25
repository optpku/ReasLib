import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section05_part1
import ReasLib.Analysis.SpecialFunctions.AlternatingHarmonic
import ReasLib.Analysis.SpecialFunctions.Exponential
import ReasLib.Analysis.SpecialFunctions.LogSeries
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e6cd7be265caf2b2e88e7534

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



section Chap04
section Section05

open scoped Topology

                                                                     
                                                     
                                

noncomputable def recovered_0 (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ n / (n.factorial : ℝ)

                                                                            
                                                                          

example : @recovered_0 = (by first | exact @_root_.realExpSeries | (apply _root_.realExpSeries <;> assumption) | (intros; apply _root_.realExpSeries <;> assumption)) := rfl
#print axioms recovered_0
noncomputable abbrev realExpSeries (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ n / (n.factorial : ℝ)

                                                                            
                                                                          

noncomputable def recovered_1 : ℝ :=
  Real.exp 1

                                                                               
                                                                                       

example : @recovered_1 = (by first | exact @_root_.realEulerNumber | (apply _root_.realEulerNumber <;> assumption) | (intros; apply _root_.realEulerNumber <;> assumption)) := rfl
#print axioms recovered_1
noncomputable abbrev realEulerNumber : ℝ :=
  Real.exp 1

                                                                               
                                                                                       

noncomputable def recovered_2 : Set.Ioi (0 : ℝ) → ℝ :=
  fun x => Real.log x

                                                            
                                                                     

example : @recovered_2 = (by first | exact @_root_.naturalLog | (apply _root_.naturalLog <;> assumption) | (intros; apply _root_.naturalLog <;> assumption)) := rfl
#print axioms recovered_2
noncomputable abbrev naturalLog : Set.Ioi (0 : ℝ) → ℝ :=
  fun x => Real.log x

                                                            
                                                                     

theorem recovered_3 :
    (∀ x : Set.Ioi (0 : ℝ), Real.exp (naturalLog x) = x.1) ∧
    (∀ y : ℝ, naturalLog ⟨Real.exp y, Real.exp_pos y⟩ = y) := by
  first
  | exact _root_.naturalLog_inverse_exp
  | solve | apply _root_.naturalLog_inverse_exp <;> assumption
  | solve | symm; apply _root_.naturalLog_inverse_exp <;> assumption

#print axioms recovered_3
alias «naturalLog_inverse_exp» := recovered_3

lemma recovered_4 :
    Summable (fun n : ℕ => (1 : ℝ) / (n.factorial : ℝ)) := by
  first
  | exact _root_.summable_one_div_factorial
  | solve | apply _root_.summable_one_div_factorial <;> assumption
  | solve | symm; apply _root_.summable_one_div_factorial <;> assumption

#print axioms recovered_4
alias «summable_one_div_factorial» := recovered_4

lemma recovered_5 :
    realEulerNumber = ∑' n : ℕ, (1 : ℝ) / (n.factorial : ℝ) := by
  first
  | exact _root_.realEulerNumber_eq_tsum
  | solve | apply _root_.realEulerNumber_eq_tsum <;> assumption
  | solve | symm; apply _root_.realEulerNumber_eq_tsum <;> assumption

#print axioms recovered_5
alias «realEulerNumber_eq_tsum» := recovered_5

lemma recovered_6 (x : ℝ) :
    Real.exp x = (Real.exp 1) ^ x := by
  first
  | exact _root_.Real.exp_one_rpow
  | exact _root_.Real.exp_one_rpow (x := x)
  | solve | apply _root_.Real.exp_one_rpow <;> assumption
  | solve | symm; apply _root_.Real.exp_one_rpow <;> assumption

#print axioms recovered_6
alias «helperForProposition_4_5_1_exp_eq_expOne_rpow» := recovered_6

lemma recovered_7 (x : ℝ) :
    (Real.exp 1) ^ x = realEulerNumber ^ x := by
  simp [realEulerNumber]
#print axioms recovered_7
alias «helperForProposition_4_5_1_realEulerNumber_rpow_rewrite» := recovered_7

theorem recovered_8 :
    ∀ x : ℝ, Real.exp x = realEulerNumber ^ x := by
  first
  | exact _root_.real_exp_eq_eulerNumber_rpow
  | solve | apply _root_.real_exp_eq_eulerNumber_rpow <;> assumption
  | solve | symm; apply _root_.real_exp_eq_eulerNumber_rpow <;> assumption

#print axioms recovered_8
alias «real_exp_eq_eulerNumber_rpow» := recovered_8

theorem recovered_9 :
    (∀ x : ℝ, Summable (fun n : ℕ => |x ^ n / (n.factorial : ℝ)|)) ∧
    (∀ x : ℝ, Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ)) ∧
    (NormedSpace.expSeries ℝ ℝ).radius = ⊤ ∧
    AnalyticOn ℝ Real.exp Set.univ := by
  first
  | exact _root_.exp_basic_properties_part_a
  | solve | apply _root_.exp_basic_properties_part_a <;> assumption
  | solve | symm; apply _root_.exp_basic_properties_part_a <;> assumption

#print axioms recovered_9
alias «exp_basic_properties_part_a» := recovered_9

theorem recovered_10 :
    Differentiable ℝ Real.exp ∧ ∀ x : ℝ, deriv Real.exp x = Real.exp x := by
  first
  | exact _root_.exp_basic_properties_part_b
  | solve | apply _root_.exp_basic_properties_part_b <;> assumption
  | solve | symm; apply _root_.exp_basic_properties_part_b <;> assumption

#print axioms recovered_10
alias «exp_basic_properties_part_b» := recovered_10

theorem recovered_11 :
    Continuous Real.exp ∧
    ∀ a b : ℝ, (∫ x in a..b, Real.exp x) = Real.exp b - Real.exp a := by
  first
  | exact _root_.exp_basic_properties_part_c
  | solve | apply _root_.exp_basic_properties_part_c <;> assumption
  | solve | symm; apply _root_.exp_basic_properties_part_c <;> assumption

#print axioms recovered_11
alias «exp_basic_properties_part_c» := recovered_11

theorem recovered_12 :
    ∀ x y : ℝ, Real.exp (x + y) = Real.exp x * Real.exp y := by
  first
  | exact _root_.Real.exp_add
  | solve | apply _root_.Real.exp_add <;> assumption
  | solve | symm; apply _root_.Real.exp_add <;> assumption

#print axioms recovered_12
alias «exp_basic_properties_part_d» := recovered_12

theorem recovered_13 :
    Real.exp 0 = 1 ∧ ∀ x : ℝ, Real.exp x > 0 ∧ Real.exp (-x) = 1 / Real.exp x := by
  first
  | exact _root_.exp_basic_properties_part_e
  | solve | apply _root_.exp_basic_properties_part_e <;> assumption
  | solve | symm; apply _root_.exp_basic_properties_part_e <;> assumption

#print axioms recovered_13
alias «exp_basic_properties_part_e» := recovered_13

theorem recovered_14 :
    StrictMono Real.exp ∧ ∀ x y : ℝ, y > x ↔ Real.exp y > Real.exp x := by
  first
  | exact _root_.exp_basic_properties_part_f
  | solve | apply _root_.exp_basic_properties_part_f <;> assumption
  | solve | symm; apply _root_.exp_basic_properties_part_f <;> assumption

#print axioms recovered_14
alias «exp_basic_properties_part_f» := recovered_14

lemma recovered_15 (x : ℝ) (_hx : 0 < x) :
    deriv Real.log x = 1 / x := by
  simpa [one_div] using (Real.deriv_log x)

/-  Helper for Theorem 4.5.7: positivity of the right endpoint from `0 < a < b`. -/

#print axioms recovered_15
alias «helperForTheorem_4_5_7_deriv_log_of_pos» := recovered_15

lemma recovered_16
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    0 < b := by
  first
  | exact _root_.lt_trans
  | exact _root_.lt_trans (a := a) (b := b) (ha := ha) (hab := hab)
  | solve | apply _root_.lt_trans <;> assumption
  | solve | symm; apply _root_.lt_trans <;> assumption

#print axioms recovered_16
alias «helperForTheorem_4_5_7_rightEndpoint_pos» := recovered_16

lemma recovered_17
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    (∫ x in a..b, (1 / x)) = Real.log (b / a) := by
  have hb : 0 < b := helperForTheorem_4_5_7_rightEndpoint_pos a b ha hab
  simpa using integral_one_div_of_pos ha hb

/-  Helper for Theorem 4.5.7: convert `log (b / a)` into `log b - log a`. -/

#print axioms recovered_17
alias «helperForTheorem_4_5_7_integral_one_div_eq_log_div» := recovered_17

lemma recovered_18
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    Real.log (b / a) = Real.log b - Real.log a := by
  have hb : 0 < b := helperForTheorem_4_5_7_rightEndpoint_pos a b ha hab
  exact Real.log_div hb.ne' ha.ne'

/-  Theorem 4.5.7 (Logarithm properties, part (a)): for every `x > 0`,
the derivative of `ln` is `ln'(x) = 1 / x`. In particular, for any `0 < a < b`,
`∫ x in a..b, (1 / x) = ln(b) - ln(a)`. -/

#print axioms recovered_18
alias «helperForTheorem_4_5_7_log_div_eq_sub» := recovered_18

theorem recovered_19 :
    (∀ x : ℝ, 0 < x → deriv Real.log x = 1 / x) ∧
    (∀ a b : ℝ, 0 < a → a < b → (∫ x in a..b, (1 / x)) = Real.log b - Real.log a) := by
  first
  | exact _root_.logarithm_properties_part_a
  | solve | apply _root_.logarithm_properties_part_a <;> assumption
  | solve | symm; apply _root_.logarithm_properties_part_a <;> assumption

#print axioms recovered_19
alias «logarithm_properties_part_a» := recovered_19

theorem recovered_20 :
    ∀ x y : ℝ, 0 < x → 0 < y → Real.log (x * y) = Real.log x + Real.log y := by
  first
  | exact _root_.logarithm_properties_part_b
  | solve | apply _root_.logarithm_properties_part_b <;> assumption
  | solve | symm; apply _root_.logarithm_properties_part_b <;> assumption

#print axioms recovered_20
alias «logarithm_properties_part_b» := recovered_20

lemma recovered_21 : Real.log 1 = 0 := by
  first
  | exact _root_.Real.log_one
  | solve | apply _root_.Real.log_one <;> assumption
  | solve | symm; apply _root_.Real.log_one <;> assumption

#print axioms recovered_21
alias «helperForTheorem_4_5_9_log_one» := recovered_21

lemma recovered_22 (x : ℝ) :
    Real.log (1 / x) = -Real.log x := by
  simpa [one_div] using (Real.log_inv x)

/-  Helper for Theorem 4.5.9: the reciprocal-log identity in the `x > 0` form. -/

#print axioms recovered_22
alias «helperForTheorem_4_5_9_log_one_div_eq_neg_log» := recovered_22

lemma recovered_23 (x : ℝ) (_hx : 0 < x) :
    Real.log (1 / x) = -Real.log x := by
  exact helperForTheorem_4_5_9_log_one_div_eq_neg_log x
#print axioms recovered_23
alias «helperForTheorem_4_5_9_log_one_div_eq_neg_log_of_pos» := recovered_23

theorem recovered_24 :
    Real.log 1 = 0 ∧ ∀ x : ℝ, 0 < x → Real.log (1 / x) = -Real.log x := by
  first
  | exact _root_.logarithm_properties_part_c
  | solve | apply _root_.logarithm_properties_part_c <;> assumption
  | solve | symm; apply _root_.logarithm_properties_part_c <;> assumption

#print axioms recovered_24
alias «logarithm_properties_part_c» := recovered_24

lemma recovered_25 {x y : ℝ} (hx : 0 < x) :
    x ^ y = Real.exp (y * Real.log x) := by
  calc
    x ^ y = Real.exp (Real.log x * y) := by
      simpa using (Real.rpow_def_of_pos hx y)
    _ = Real.exp (y * Real.log x) := by
      rw [mul_comm]

/-  Helper for Theorem 4.5.10: the logarithm of a real power for positive base. -/

#print axioms recovered_25
alias «helperForTheorem_4_5_10_rpow_def_of_pos» := recovered_25

lemma recovered_26 {x y : ℝ} (hx : 0 < x) :
    Real.log (x ^ y) = y * Real.log x := by
  first
  | exact _root_.Real.log_rpow
  | exact _root_.Real.log_rpow (x := x) (y := y) (hx := hx)
  | solve | apply _root_.Real.log_rpow <;> assumption
  | solve | symm; apply _root_.Real.log_rpow <;> assumption

#print axioms recovered_26
alias «helperForTheorem_4_5_10_log_rpow_of_pos» := recovered_26

theorem recovered_27 :
    ∀ x y : ℝ, 0 < x → Real.log (x ^ y) = y * Real.log x := by
  first
  | exact _root_.logarithm_properties_part_d
  | solve | apply _root_.logarithm_properties_part_d <;> assumption
  | solve | symm; apply _root_.logarithm_properties_part_d <;> assumption

#print axioms recovered_27
alias «logarithm_properties_part_d» := recovered_27

lemma recovered_28
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.log (1 - x) = -∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  rcases hx with ⟨hx_left, hx_right⟩
  have h_abs : |x| < 1 := by
    exact (abs_lt).2 ⟨hx_left, hx_right⟩
  have hHasSum := Real.hasSum_pow_div_log_of_abs_lt_one h_abs
  have hTsum : (∑' n : ℕ, x ^ (n + 1) / (↑n + 1)) = -Real.log (1 - x) := hHasSum.tsum_eq
  calc
    Real.log (1 - x) = -(-Real.log (1 - x)) := by ring
    _ = -∑' n : ℕ, x ^ (n + 1) / (↑n + 1) := by rw [← hTsum]
    _ = -∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by simp [Nat.cast_add, Nat.cast_one]

/-  Helper for Theorem 4.5.11: rewrite the centered logarithm-series term. -/

#print axioms recovered_28
alias «helperForTheorem_4_5_11_log_one_sub_eq_neg_tsum_of_mem_Ioo_neg_one_one» := recovered_28

lemma recovered_29 (x : ℝ) (n : ℕ) :
    ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1) =
      -((1 - x) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.LogSeries.0.Real.logSeries_term_rewrite_center_one")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.LogSeries.0.Real.logSeries_term_rewrite_center_one") (x := x) (n := n)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.LogSeries.0.Real.logSeries_term_rewrite_center_one") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.LogSeries.0.Real.logSeries_term_rewrite_center_one") <;> assumption

#print axioms recovered_29
alias «helperForTheorem_4_5_11_term_rewrite_center_one» := recovered_29

lemma recovered_30
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    (Real.log x = ∑' n : ℕ,
      ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1)) ∧
    Summable (fun n : ℕ =>
      ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1)) := by
  first
  | exact _root_.Real.log_eq_tsum_center_one_and_summable
  | exact _root_.Real.log_eq_tsum_center_one_and_summable (x := x) (hx := hx)
  | solve | apply _root_.Real.log_eq_tsum_center_one_and_summable <;> assumption
  | solve | symm; apply _root_.Real.log_eq_tsum_center_one_and_summable <;> assumption

#print axioms recovered_30
alias «helperForTheorem_4_5_11_log_eq_and_summable_inside_radius» := recovered_30

lemma recovered_31
    {x : ℝ} (hx : 1 < |x - 1|) :
    ¬Summable (fun n : ℕ =>
      ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1)) := by
  first
  | exact _root_.Real.not_summable_logSeries_of_one_lt_abs_sub_one
  | exact _root_.Real.not_summable_logSeries_of_one_lt_abs_sub_one (x := x) (hx := hx)
  | solve | apply _root_.Real.not_summable_logSeries_of_one_lt_abs_sub_one <;> assumption
  | solve | symm; apply _root_.Real.not_summable_logSeries_of_one_lt_abs_sub_one <;> assumption

#print axioms recovered_31
alias «helperForTheorem_4_5_11_not_summable_outside_radius» := recovered_31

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
  | solve | symm; apply _root_.logarithm_properties_part_e <;> assumption

#print axioms recovered_32
alias «logarithm_properties_part_e» := recovered_32

lemma recovered_33
    (n : ℕ) :
    |(-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)| = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.AlternatingHarmonic.0.Real.abs_alternating_harmonic_term")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.AlternatingHarmonic.0.Real.abs_alternating_harmonic_term") (n := n)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.AlternatingHarmonic.0.Real.abs_alternating_harmonic_term") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.AlternatingHarmonic.0.Real.abs_alternating_harmonic_term") <;> assumption

#print axioms recovered_33
alias «helperForProposition_4_5_2_abs_alternating_harmonic_term» := recovered_33

lemma recovered_34 :
    Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) →
      Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
  intro hAlt
  have hAbs : Summable (fun n : ℕ => |(-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)|) := hAlt.abs
  have hShiftHarmonic : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    refine hAbs.congr ?_
    intro n
    simpa using helperForProposition_4_5_2_abs_alternating_harmonic_term n
  exact (summable_nat_add_iff 1).1 (by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using hShiftHarmonic)

/-  Helper for Proposition 4.5.2: under Lean's default (unconditional) `Summable`,
the alternating harmonic series is not summable. -/

#print axioms recovered_34
alias «helperForProposition_4_5_2_summable_alternating_implies_summable_harmonic» := recovered_34

lemma recovered_35 :
    ¬ Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) := by
  intro hAlt
  exact Real.not_summable_one_div_natCast
    (helperForProposition_4_5_2_summable_alternating_implies_summable_harmonic hAlt)

/-  Helper for Proposition 4.5.2: any putative witness of the target conjunction
would force a `Summable` claim that is already refuted under Lean's
unconditional `Summable` semantics on `ℕ`. -/

#print axioms recovered_35
alias «helperForProposition_4_5_2_not_summable_unconditional_alternating_harmonic» := recovered_35

lemma recovered_36 :
    (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) →
      ¬ Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) := by
  intro _h
  exact helperForProposition_4_5_2_not_summable_unconditional_alternating_harmonic

/-  Helper for Proposition 4.5.2: `Real.log 2` is nonzero. -/

#print axioms recovered_36
alias «helperForProposition_4_5_2_target_conjunction_implies_not_summable» := recovered_36

lemma recovered_37 :
    Real.log 2 ≠ (0 : ℝ) := by
  exact ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))

/-  Helper for Proposition 4.5.2: under Lean's default unconditional `Summable`
semantics on `ℕ`, the alternating-harmonic `tsum` is forced to be `0`. -/

#print axioms recovered_37
alias «helperForProposition_4_5_2_log_two_ne_zero» := recovered_37

lemma recovered_38 :
    (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = 0 := by
  exact tsum_eq_zero_of_not_summable
    helperForProposition_4_5_2_not_summable_unconditional_alternating_harmonic

/-  Helper for Proposition 4.5.2: under Lean's default unconditional `Summable`
semantics on `ℕ`, the asserted `tsum = log 2` identity cannot hold. -/

#print axioms recovered_38
alias «helperForProposition_4_5_2_tsum_eq_zero_unconditional» := recovered_38

lemma recovered_39 :
    ¬ ((∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) := by
  first
  | exact _root_.helperForProposition_4_5_2_not_tsum_eq_log_two_unconditional
  | solve | apply _root_.helperForProposition_4_5_2_not_tsum_eq_log_two_unconditional <;> assumption
  | solve | symm; apply _root_.helperForProposition_4_5_2_not_tsum_eq_log_two_unconditional <;> assumption

#print axioms recovered_39
alias «helperForProposition_4_5_2_not_tsum_eq_log_two_unconditional» := recovered_39

lemma recovered_40 :
    (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) →
      Real.log 2 = 0 := by
  intro h
  have hTsumZero :
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = 0 :=
    helperForProposition_4_5_2_tsum_eq_zero_unconditional
  exact h.2.symm.trans hTsumZero

/-  Helper for Proposition 4.5.2: any proof of the target conjunction directly
contradicts `Real.log 2 ≠ 0`. -/

#print axioms recovered_40
alias «helperForProposition_4_5_2_target_conjunction_implies_log_two_eq_zero» := recovered_40

lemma recovered_41 :
    (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) → False := by
  intro h
  exact helperForProposition_4_5_2_log_two_ne_zero
    (helperForProposition_4_5_2_target_conjunction_implies_log_two_eq_zero h)

/-  Helper for Proposition 4.5.2: the target conjunction is inconsistent under
Lean's default (unconditional) `Summable` on `ℕ`. -/

#print axioms recovered_41
alias «helperForProposition_4_5_2_target_conjunction_implies_false_via_log_two» := recovered_41

lemma recovered_42 :
    ¬ (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) := by
  intro h
  exact helperForProposition_4_5_2_not_tsum_eq_log_two_unconditional h.2

/-  Helper for Proposition 4.5.2: any proof of the target conjunction would force
summability of the (unshifted) harmonic series. -/

#print axioms recovered_42
alias «helperForProposition_4_5_2_not_target_conjunction_unconditional» := recovered_42

lemma recovered_43 :
    (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) →
      Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
  intro h
  exact helperForProposition_4_5_2_summable_alternating_implies_summable_harmonic h.1

/-  Helper for Proposition 4.5.2: the target conjunction yields a contradiction
with `Real.not_summable_one_div_natCast`. -/

#print axioms recovered_43
alias «helperForProposition_4_5_2_target_conjunction_implies_summable_harmonic» := recovered_43

lemma recovered_44 :
    (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) → False := by
  intro h
  exact Real.not_summable_one_div_natCast
    (helperForProposition_4_5_2_target_conjunction_implies_summable_harmonic h)

/-  Helper for Proposition 4.5.2: contradiction with harmonic divergence yields
direct negation of the target conjunction. -/

#print axioms recovered_44
alias «helperForProposition_4_5_2_target_conjunction_implies_false_via_harmonic» := recovered_44

lemma recovered_45 :
    ¬ (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) := by
  intro h
  exact helperForProposition_4_5_2_target_conjunction_implies_false_via_harmonic h

/-  Helper for Proposition 4.5.2: under Lean's default unconditional `Summable`
semantics on `ℕ`, the target conjunction is equivalent to `False`. -/

#print axioms recovered_45
alias «helperForProposition_4_5_2_not_target_conjunction_via_harmonic_divergence» := recovered_45

lemma recovered_46 :
    (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) ↔ False := by
  constructor
  · intro h
    exact helperForProposition_4_5_2_not_target_conjunction_unconditional h
  · intro h
    exact False.elim h
#print axioms recovered_46
alias «helperForProposition_4_5_2_target_conjunction_iff_false» := recovered_46

lemma recovered_47 :
    (¬ Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ))) ∧
    ¬ ((∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) := by
  first
  | exact _root_.helperForProposition_4_5_2_unconditional_obstructions
  | solve | apply _root_.helperForProposition_4_5_2_unconditional_obstructions <;> assumption
  | solve | symm; apply _root_.helperForProposition_4_5_2_unconditional_obstructions <;> assumption

#print axioms recovered_47
alias «helperForProposition_4_5_2_unconditional_obstructions» := recovered_47

lemma recovered_48 :
    ∃ l : ℝ, Filter.Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ))
      Filter.atTop (nhds l) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.AlternatingHarmonic.0.Real.alternating_harmonic_partial_sums_tendsto_some_limit")
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.AlternatingHarmonic.0.Real.alternating_harmonic_partial_sums_tendsto_some_limit") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.AlternatingHarmonic.0.Real.alternating_harmonic_partial_sums_tendsto_some_limit") <;> assumption

#print axioms recovered_48
alias «helperForProposition_4_5_2_partial_sums_tendsto_some_limit» := recovered_48

lemma recovered_49 :
    (Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2) →
      Filter.Tendsto
        (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (Real.log 2)) := by
  intro h
  have hTendstoTsum :
      Filter.Tendsto
        (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ))
        Filter.atTop
        (nhds (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ))) := by
    exact Summable.tendsto_sum_tsum_nat h.1
  exact h.2 ▸ hTendstoTsum

/-  Helper for Proposition 4.5.2: the limit of alternating-harmonic partial sums,
when it exists, is unique. -/

#print axioms recovered_49
alias «helperForProposition_4_5_2_target_conjunction_implies_partial_sums_tendsto_log_two» := recovered_49

lemma recovered_50
    {l₁ l₂ : ℝ}
    (h₁ : Filter.Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ))
      Filter.atTop (nhds l₁))
    (h₂ : Filter.Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ))
      Filter.atTop (nhds l₂)) :
    l₁ = l₂ := by
  exact tendsto_nhds_unique h₁ h₂

/-  Helper for Proposition 4.5.2: under the target conjunction, any candidate
limit of alternating-harmonic partial sums must equal `Real.log 2`. -/

#print axioms recovered_50
alias «helperForProposition_4_5_2_partial_sums_limit_unique» := recovered_50

lemma recovered_51
    (h : Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) = Real.log 2)
    {l : ℝ}
    (hl : Filter.Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ))
      Filter.atTop (nhds l)) :
    l = Real.log 2 := by
  exact helperForProposition_4_5_2_partial_sums_limit_unique hl
    (helperForProposition_4_5_2_target_conjunction_implies_partial_sums_tendsto_log_two h)
#print axioms recovered_51
alias «helperForProposition_4_5_2_target_conjunction_forces_unique_limit_log_two» := recovered_51

theorem recovered_52 :
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ))
      Filter.atTop
      (nhds (Real.log 2)) := by
  first
  | exact _root_.Real.tendsto_sum_range_alternating_harmonic
  | solve | apply _root_.Real.tendsto_sum_range_alternating_harmonic <;> assumption
  | solve | symm; apply _root_.Real.tendsto_sum_range_alternating_harmonic <;> assumption

#print axioms recovered_52
alias «alternating_harmonic_summable_and_tsum_eq_log_two» := recovered_52
end Section05
end Chap04



end Recovery_F_e6cd7be265caf2b2e88e7534
