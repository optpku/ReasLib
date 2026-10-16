import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section07_part2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_44089477b84d812d19aad3c1




section Chap04
section Section07

/-  Helper for Theorem 4.7.9: shifting by `firstPositiveSineZero / 2` converts
`Real.sin` to `Real.cos`. -/

lemma recovered_0 (x : ℝ) :
    Real.sin (x + firstPositiveSineZero / 2) = Real.cos x := by
  first
  | exact _root_.helperForTheorem_4_7_9_sin_shift_half_firstPositiveSineZero_eq_cos
  | solve | apply _root_.helperForTheorem_4_7_9_sin_shift_half_firstPositiveSineZero_eq_cos <;> assumption

#print axioms recovered_0

lemma recovered_1 (x : ℝ) :
    (x + firstPositiveSineZero / 2) / firstPositiveSineZero =
      x / firstPositiveSineZero + (1 / 2 : ℝ) := by
  first
  | exact _root_.helperForTheorem_4_7_9_shifted_division_formula
  | solve | apply _root_.helperForTheorem_4_7_9_shifted_division_formula <;> assumption

#print axioms recovered_1

lemma recovered_2 (x : ℝ) :
    (∃ n : ℤ, (x + firstPositiveSineZero / 2) / firstPositiveSineZero = (n : ℝ)) ↔
      (∃ n : ℤ, x / firstPositiveSineZero = (n : ℝ) + (1 / 2 : ℝ)) := by
  first
  | exact _root_.helperForTheorem_4_7_9_exists_integer_shifted_iff_half_integer
  | solve | apply _root_.helperForTheorem_4_7_9_exists_integer_shifted_iff_half_integer <;> assumption

#print axioms recovered_2

lemma recovered_3 (x : ℝ) :
    Real.cos x = 0 ↔ Real.sin (x + firstPositiveSineZero / 2) = 0 := by
  first
  | exact _root_.helperForTheorem_4_7_9_cos_zero_iff_shifted_sin_zero
  | solve | apply _root_.helperForTheorem_4_7_9_cos_zero_iff_shifted_sin_zero <;> assumption

#print axioms recovered_3

theorem recovered_4 (x : ℝ) :
    Real.cos x = 0 ↔ ∃ n : ℤ, x / firstPositiveSineZero = (n : ℝ) + (1 / 2 : ℝ) := by
  first
  | exact _root_.real_cos_eq_zero_iff_div_firstPositiveSineZero_half_integer
  | solve | apply _root_.real_cos_eq_zero_iff_div_firstPositiveSineZero_half_integer <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    HasSum (fun n : ℕ => (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ))) (Real.pi / 4)
      (SummationFilter.conditional ℕ) := by
  first
  | exact _root_.hasSum_alternating_inv_odd_pi_div_four_conditional
  | solve | apply _root_.hasSum_alternating_inv_odd_pi_div_four_conditional <;> assumption

#print axioms recovered_5

lemma recovered_6 :
    firstPositiveSineZero =
      4 * ∑'[SummationFilter.conditional ℕ] n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ)) := by
  first
  | exact _root_.firstPositiveSineZero_eq_four_mul_conditional_tsum_alternating_inv_odd
  | solve | apply _root_.firstPositiveSineZero_eq_four_mul_conditional_tsum_alternating_inv_odd <;> assumption

#print axioms recovered_6

lemma recovered_7 :
    ¬ Summable (fun n : ℕ => (1 : ℝ) / (2 * n + 1 : ℝ)) := by
  first
  | exact _root_.helperForProposition_4_7_11_not_summable_inv_odd
  | solve | apply _root_.helperForProposition_4_7_11_not_summable_inv_odd <;> assumption

#print axioms recovered_7

lemma recovered_8 :
    ¬ Summable (fun n : ℕ => (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ))) := by
  first
  | exact _root_.helperForProposition_4_7_11_not_summable_alternating_inv_odd
  | solve | apply _root_.helperForProposition_4_7_11_not_summable_alternating_inv_odd <;> assumption

#print axioms recovered_8

lemma recovered_9 :
    (∑' n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ))) = 0 := by
  first
  | exact _root_.helperForProposition_4_7_11_tsum_alternating_inv_odd_eq_zero
  | solve | apply _root_.helperForProposition_4_7_11_tsum_alternating_inv_odd_eq_zero <;> assumption

#print axioms recovered_9

lemma recovered_10 :
    4 * ∑' n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ)) = 0 := by
  first
  | exact _root_.helperForProposition_4_7_11_four_mul_tsum_alternating_inv_odd_eq_zero
  | solve | apply _root_.helperForProposition_4_7_11_four_mul_tsum_alternating_inv_odd_eq_zero <;> assumption

#print axioms recovered_10

lemma recovered_11
    (hmain : firstPositiveSineZero =
      4 * ∑' n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ))) :
    firstPositiveSineZero = 0 := by
  first
  | exact _root_.firstPositiveSineZero_eq_zero_of_eq_four_mul_tsum_alternating_inv_odd
  | solve | apply _root_.firstPositiveSineZero_eq_zero_of_eq_four_mul_tsum_alternating_inv_odd <;> assumption

#print axioms recovered_11

lemma recovered_12 :
    4 - 4 / 3 < firstPositiveSineZero := by
  first
  | exact _root_.helperForProposition_4_7_11_lower_bound
  | solve | apply _root_.helperForProposition_4_7_11_lower_bound <;> assumption

#print axioms recovered_12

lemma recovered_13 :
    firstPositiveSineZero < 4 := by
  first
  | exact _root_.helperForProposition_4_7_11_upper_bound
  | solve | apply _root_.helperForProposition_4_7_11_upper_bound <;> assumption

#print axioms recovered_13

lemma recovered_14 :
    4 - 4 / 3 < firstPositiveSineZero ∧ firstPositiveSineZero < 4 := by
  first
  | exact _root_.helperForProposition_4_7_11_bounds_conjunction
  | solve | apply _root_.helperForProposition_4_7_11_bounds_conjunction <;> assumption

#print axioms recovered_14

lemma recovered_15 :
    ¬ firstPositiveSineZero = 4 * ∑' n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ)) := by
  first
  | exact _root_.not_firstPositiveSineZero_eq_four_mul_tsum_alternating_inv_odd
  | solve | apply _root_.not_firstPositiveSineZero_eq_four_mul_tsum_alternating_inv_odd <;> assumption

#print axioms recovered_15

lemma recovered_16 :
    ¬ (firstPositiveSineZero = 4 * ∑' n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ)) ∧
      4 - 4 / 3 < firstPositiveSineZero ∧ firstPositiveSineZero < 4) := by
  first
  | exact _root_.helperForProposition_4_7_11_not_target_conjunction
  | solve | apply _root_.helperForProposition_4_7_11_not_target_conjunction <;> assumption

#print axioms recovered_16

lemma recovered_17
    (hmain : firstPositiveSineZero =
      4 * ∑' n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ)))
    (hbounds : 4 - 4 / 3 < firstPositiveSineZero ∧ firstPositiveSineZero < 4) : False := by
  first
  | exact _root_.helperForProposition_4_7_11_false_of_main_conjunct_and_bounds
  | solve | apply _root_.helperForProposition_4_7_11_false_of_main_conjunct_and_bounds <;> assumption

#print axioms recovered_17

theorem recovered_18 :
    firstPositiveSineZero =
      4 * ∑'[SummationFilter.conditional ℕ] n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ)) ∧
    4 - 4 / 3 < firstPositiveSineZero ∧ firstPositiveSineZero < 4 := by
  first
  | exact _root_.firstPositiveSineZero_eq_four_mul_tsum_alternating_inv_odd_and_bounds
  | solve | apply _root_.firstPositiveSineZero_eq_four_mul_tsum_alternating_inv_odd_and_bounds <;> assumption

#print axioms recovered_18

lemma recovered_19 (n : ℕ) :
    Continuous (fun x : ℝ =>
      (1 / (4 : ℝ) ^ (n + 1)) *
        Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero * x)) := by
  first
  | exact _root_.helperForProposition_4_7_12_termContinuous
  | solve | apply _root_.helperForProposition_4_7_12_termContinuous <;> assumption

#print axioms recovered_19

lemma recovered_20 :
    Summable (fun n : ℕ => 1 / (4 : ℝ) ^ (n + 1)) := by
  first
  | exact _root_.helperForProposition_4_7_12_majorantSummable
  | solve | apply _root_.helperForProposition_4_7_12_majorantSummable <;> assumption

#print axioms recovered_20

lemma recovered_21 (n : ℕ) (x : ℝ) :
    ‖(1 / (4 : ℝ) ^ (n + 1)) *
        Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero * x)‖ ≤
      1 / (4 : ℝ) ^ (n + 1) := by
  first
  | exact _root_.helperForProposition_4_7_12_termNormBound
  | solve | apply _root_.helperForProposition_4_7_12_termNormBound <;> assumption

#print axioms recovered_21

lemma recovered_22 :
    TendstoUniformly
      (fun N => fun x =>
        Finset.sum (Finset.range N) (fun n =>
          (1 / (4 : ℝ) ^ (n + 1)) *
            Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero * x)))
      scaledCosineSeriesFunction
      Filter.atTop := by
  first
  | exact _root_.helperForProposition_4_7_12_uniformLimit_raw
  | solve | apply _root_.helperForProposition_4_7_12_uniformLimit_raw <;> assumption

#print axioms recovered_22

lemma recovered_23 (N : ℕ) :
    Continuous (fun x : ℝ =>
      Finset.sum (Finset.range N) (fun n =>
        (1 / (4 : ℝ) ^ (n + 1)) *
          Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero * x))) := by
  first
  | exact _root_.helperForProposition_4_7_12_partialSumsContinuous
  | solve | apply _root_.helperForProposition_4_7_12_partialSumsContinuous <;> assumption

#print axioms recovered_23

theorem recovered_24 :
    TendstoUniformly
      (fun N => fun x =>
        Finset.sum (Finset.range N) (fun n =>
          (1 / (4 : ℝ) ^ (n + 1)) *
            Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero * x)))
      scaledCosineSeriesFunction Filter.atTop ∧
    Continuous scaledCosineSeriesFunction := by
  first
  | exact _root_.scaledCosineSeries_uniformly_convergent_and_continuous
  | solve | apply _root_.scaledCosineSeries_uniformly_convergent_and_continuous <;> assumption

#print axioms recovered_24

noncomputable def recovered_25 (j : ℤ) (m n : ℕ) : ℝ :=
  ((1 / (4 : ℝ) ^ (n + 1)) *
      Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero *
        (((j + 1 : ℤ) : ℝ) / ((32 : ℝ) ^ m)))) -
    ((1 / (4 : ℝ) ^ (n + 1)) *
      Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero *
        ((j : ℝ) / ((32 : ℝ) ^ m))) )

/-  Helper for Proposition 4.7.13: pointwise summability of the cosine series. -/

example : @recovered_25 = @_root_.helperForProposition_4_7_13_diffTerm := rfl
#print axioms recovered_25

lemma recovered_26 (x : ℝ) :
    Summable (fun n : ℕ =>
      (1 / (4 : ℝ) ^ (n + 1)) *
        Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero * x)) := by
  first
  | exact _root_.helperForProposition_4_7_13_seriesSummableAtPoint
  | solve | apply _root_.helperForProposition_4_7_13_seriesSummableAtPoint <;> assumption

#print axioms recovered_26

lemma recovered_27
    (m n : ℕ) (hmn : m ≤ n) :
    ∃ k : ℕ,
      ((32 : ℝ) ^ (n + 1 - m)) * firstPositiveSineZero = (k : ℝ) * (2 * Real.pi) := by
  first
  | exact _root_.helperForProposition_4_7_13_phaseShift_asTwoPiMultiple
  | solve | apply _root_.helperForProposition_4_7_13_phaseShift_asTwoPiMultiple <;> assumption

#print axioms recovered_27

lemma recovered_28
    (j : ℤ) (m n : ℕ) (hnm : m ≤ n) :
    helperForProposition_4_7_13_diffTerm j m n = 0 := by
  first
  | exact _root_.helperForProposition_4_7_13_highModesVanish
  | solve | apply _root_.helperForProposition_4_7_13_highModesVanish <;> assumption

#print axioms recovered_28

lemma recovered_29
    (j : ℤ) (m : ℕ) :
    scaledCosineSeriesFunction (((j + 1 : ℤ) : ℝ) / ((32 : ℝ) ^ m)) -
        scaledCosineSeriesFunction ((j : ℝ) / ((32 : ℝ) ^ m)) =
      ∑ n ∈ Finset.range m, helperForProposition_4_7_13_diffTerm j m n := by
  first
  | exact _root_.helperForProposition_4_7_13_increment_asFiniteSum
  | solve | apply _root_.helperForProposition_4_7_13_increment_asFiniteSum <;> assumption

#print axioms recovered_29

lemma recovered_30
    (j : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    |helperForProposition_4_7_13_diffTerm j m (m - 1)| = 2 / (4 : ℝ) ^ m := by
  first
  | exact _root_.helperForProposition_4_7_13_mainMode_exact
  | solve | apply _root_.helperForProposition_4_7_13_mainMode_exact <;> assumption

#print axioms recovered_30

lemma recovered_31
    (m : ℕ) (hm : 1 ≤ m) :
    (∑ n ∈ Finset.range (m - 1), (8 : ℝ) ^ (n + 1)) ≤ ((8 : ℝ) ^ m) / 7 := by
  first
  | exact _root_.helperForProposition_4_7_13_sumPowEight_bound
  | solve | apply _root_.helperForProposition_4_7_13_sumPowEight_bound <;> assumption

#print axioms recovered_31

lemma recovered_32
    (j : ℤ) (m n : ℕ) :
    |helperForProposition_4_7_13_diffTerm j m n| ≤
      (Real.pi / (32 : ℝ) ^ m) * (8 : ℝ) ^ (n + 1) := by
  first
  | exact _root_.helperForProposition_4_7_13_singleLowMode_absBound
  | solve | apply _root_.helperForProposition_4_7_13_singleLowMode_absBound <;> assumption

#print axioms recovered_32

lemma recovered_33
    (j : ℤ) (m : ℕ) :
    (∑ n ∈ Finset.range (m - 1), |helperForProposition_4_7_13_diffTerm j m n|) ≤
      (Real.pi / (32 : ℝ) ^ m) *
        (∑ n ∈ Finset.range (m - 1), (8 : ℝ) ^ (n + 1)) := by
  first
  | exact _root_.helperForProposition_4_7_13_lowMode_sumAbs_bound
  | solve | apply _root_.helperForProposition_4_7_13_lowMode_sumAbs_bound <;> assumption

#print axioms recovered_33

lemma recovered_34
    (m : ℕ) (hm : 1 ≤ m) :
    (Real.pi / (32 : ℝ) ^ m) * (((8 : ℝ) ^ m) / 7) ≤ 1 / (4 : ℝ) ^ m := by
  first
  | exact _root_.helperForProposition_4_7_13_lowMode_series_to_quarterPow
  | solve | apply _root_.helperForProposition_4_7_13_lowMode_series_to_quarterPow <;> assumption

#print axioms recovered_34

lemma recovered_35
    (j : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    |∑ n ∈ Finset.range (m - 1), helperForProposition_4_7_13_diffTerm j m n| ≤
      1 / (4 : ℝ) ^ m := by
  first
  | exact _root_.helperForProposition_4_7_13_lowModes_bound
  | solve | apply _root_.helperForProposition_4_7_13_lowModes_bound <;> assumption

#print axioms recovered_35

lemma recovered_36
    (m : ℕ) {main error : ℝ}
    (hmain : |main| = 2 / (4 : ℝ) ^ m)
    (herror : |error| ≤ 1 / (4 : ℝ) ^ m) :
    |main + error| ≥ 1 / (4 : ℝ) ^ m := by
  first
  | exact _root_.helperForProposition_4_7_13_absLowerBound_from_main_plus_error
  | solve | apply _root_.helperForProposition_4_7_13_absLowerBound_from_main_plus_error <;> assumption

#print axioms recovered_36

theorem recovered_37
    (j : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    |scaledCosineSeriesFunction (((j + 1 : ℤ) : ℝ) / ((32 : ℝ) ^ m)) -
        scaledCosineSeriesFunction ((j : ℝ) / ((32 : ℝ) ^ m))| ≥
      (1 / ((4 : ℝ) ^ m)) := by
  first
  | exact _root_.scaledCosineSeries_increment_lower_bound
  | solve | apply _root_.scaledCosineSeries_increment_lower_bound <;> assumption

#print axioms recovered_37
end Section07
end Chap04



end Recovery_F_44089477b84d812d19aad3c1
