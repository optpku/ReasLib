/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import Mathlib.Analysis.Complex.ExponentialBounds
import ReasLib.Analysis.SpecialFunctions.Exponential
import LeanCert.Tactic.IntervalAuto

/-!
# Numerical bounds used in explicit estimates for primes

The logarithms of small primes are enclosed by certified interval arithmetic.
Composite arguments reduce to small prime factors. For exponential tails at
rational arguments, use `Real.exp_neg_lt_of_pow_lt` with integer powers and
`norm_num`, or `Real.exp_neg_lt_one_e_neg_100` beyond 231.
-/

namespace ExplicitBounds

open Real

lemma log_7_gt : 1.945910 < log 7 := by interval_auto (trust := kernel)
lemma log_7_lt : log 7 < 1.945911 := by interval_auto (trust := kernel)

lemma log_10_gt : 2.302585 < log 10 := by
  rw [log_ten_eq]
  linarith [log_two_gt_d9, log_five_gt_d9]

lemma log_10_lt : log 10 < 2.302586 := by
  rw [log_ten_eq]
  linarith [log_two_lt_d9, log_five_lt_d9]

lemma log_11_gt : 2.397895 < log 11 := by interval_auto (trust := kernel)
lemma log_11_lt : log 11 < 2.397896 := by interval_auto (trust := kernel)

lemma log_13_gt : 2.564949 < log 13 := by interval_auto (trust := kernel)
lemma log_13_lt : log 13 < 2.564950 := by interval_auto (trust := kernel)

lemma log_17_gt : 2.833213 < log 17 := by interval_auto (trust := kernel)
lemma log_17_lt : log 17 < 2.833214 := by interval_auto (trust := kernel)

lemma log_19_gt : 2.944438 < log 19 := by interval_auto (trust := kernel)
lemma log_19_lt : log 19 < 2.944439 := by interval_auto (trust := kernel)

lemma log_23_gt : 3.135494 < log 23 := by interval_auto (trust := kernel)
lemma log_23_lt : log 23 < 3.135495 := by interval_auto (trust := kernel)

lemma log_29_gt : 3.367295 < log 29 := by interval_auto (trust := kernel)
lemma log_29_lt : log 29 < 3.367296 := by interval_auto (trust := kernel)

lemma log_6 : log 6 = log 2 + log 3 := by
  rw [show (6 : ℝ) = 2 * 3 from by norm_num, Real.log_mul (by norm_num) (by norm_num)]

lemma log_8 : log 8 = 3 * log 2 := by
  rw [show (8 : ℝ) = 2 ^ (3 : ℕ) from by norm_num, Real.log_pow]; push_cast; ring

lemma log_9 : log 9 = 2 * log 3 := by
  rw [show (9 : ℝ) = 3 ^ (2 : ℕ) from by norm_num, Real.log_pow]; push_cast; ring

lemma log_12 : log 12 = 2 * log 2 + log 3 := by
  rw [show (12 : ℝ) = 4 * 3 from by norm_num,
      Real.log_mul (by norm_num) (by norm_num), log_four_eq]

lemma log_14 : log 14 = log 2 + log 7 := by
  rw [show (14 : ℝ) = 2 * 7 from by norm_num, Real.log_mul (by norm_num) (by norm_num)]

lemma log_15 : log 15 = log 3 + log 5 := by
  rw [show (15 : ℝ) = 3 * 5 from by norm_num, Real.log_mul (by norm_num) (by norm_num)]

lemma log_16 : log 16 = 4 * log 2 := by
  rw [show (16 : ℝ) = 2 ^ (4 : ℕ) from by norm_num, Real.log_pow]; push_cast; ring

lemma log_18 : log 18 = log 2 + 2 * log 3 := by
  rw [show (18 : ℝ) = 2 * 9 from by norm_num,
      Real.log_mul (by norm_num) (by norm_num), log_9]

lemma log_20 : log 20 = 2 * log 2 + log 5 := by
  rw [show (20 : ℝ) = 4 * 5 from by norm_num,
      Real.log_mul (by norm_num) (by norm_num), log_four_eq]

lemma log_30_eq : log 30 = log 3 + log 10 := by
  rw [show (30 : ℝ) = 3 * 10 by norm_num, log_mul (by norm_num) (by norm_num)]

lemma log_30_gt : 3.401197 < log 30 := by
  rw [log_30_eq]
  linarith [log_three_gt_d9, log_10_gt]

lemma log_30_lt : log 30 < 3.401198 := by
  rw [log_30_eq, log_ten_eq]
  linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9]

lemma log_32_gt : 3.465735 < log 32 := by
  rw [show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow]
  norm_num
  linarith [log_two_gt_d9]

lemma log_32_lt : log 32 < 3.465736 := by
  rw [show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow]
  norm_num
  linarith [log_two_lt_d9]

lemma exp_neg_half_lt : exp (-(1/2 : ℝ)) < 0.6065306598 :=
  exp_neg_lt_of_pow_lt 1 2 (by norm_num) (by norm_num) (by norm_num)

lemma exp_neg_two_thirds_lt : exp (-(2/3 : ℝ)) < 0.5134171191 :=
  exp_neg_lt_of_pow_lt 2 3 (by norm_num) (by norm_num) (by norm_num)

lemma exp_neg_three_quarters_lt : exp (-(3/4 : ℝ)) < 0.4723665528 :=
  exp_neg_lt_of_pow_lt 3 4 (by norm_num) (by norm_num) (by norm_num)

lemma exp_neg_four_fifths_lt : exp (-(4/5 : ℝ)) < 0.4493289642 :=
  exp_neg_lt_of_pow_lt 4 5 (by norm_num) (by norm_num) (by norm_num)

lemma exp_neg_lt_one_e_neg_20 {x : ℝ} (hx : 50 ≤ x) : exp (-x) < 1e-20 :=
  exp_neg_lt_of_pow_lt 50 1 (by norm_num) (by simpa using hx) (by norm_num)

lemma log_2_353_gt : (0.855 : ℝ) < log 2.353 := by interval_auto (trust := kernel)
lemma log_3_2_gt : (1.163 : ℝ) < log 3.2 := by interval_auto (trust := kernel)
lemma exp_1_112_lt : exp (1.112 : ℝ) < 3.041 := by interval_auto (trust := kernel)
lemma log_6_58_gt : (1.884034 : ℝ) < log 6.58 := by interval_auto (trust := kernel)
lemma log_log_6_58_gt : (0.633415 : ℝ) < log (log 6.58) := by interval_auto (trust := kernel)
lemma log_11723_lt : log (11723 : ℝ) ≤ 937 / 100 := by interval_auto (trust := kernel)

lemma log_5e10_mem_Icc : log 5e10 ∈ Set.Icc (24.6352888 : ℝ) 24.6352889 := by
  rw [show (5e10 : ℝ) = 5 * 10 ^ 10 by norm_num, log_mul (by norm_num) (by norm_num),
    log_pow, log_ten_eq]
  norm_num
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9, log_five_gt_d9, log_five_lt_d9]

lemma log_32e12_mem_Icc : log 32e12 ∈ Set.Icc (31.0967570 : ℝ) 31.0967571 := by
  rw [show (32e12 : ℝ) = 2 ^ 5 * 10 ^ 12 by norm_num, log_mul (by norm_num) (by norm_num),
    log_pow, log_pow, log_ten_eq]
  norm_num
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9, log_five_gt_d9, log_five_lt_d9]

/-! ## Cubic logarithm bounds in Dusart's argument -/

lemma log_130_lt : log 130 < 4.868 := by interval_auto (trust := kernel)
lemma log_155_lt : log 155 < 5.044 := by interval_auto (trust := kernel)
lemma log_200_lt : log 200 < 5.299 := by interval_auto (trust := kernel)
lemma log_300_lt : log 300 < 5.704 := by interval_auto (trust := kernel)
lemma log_550_lt : log 550 < 6.310 := by interval_auto (trust := kernel)
lemma log_1500_lt : log 1500 < 7.314 := by interval_auto (trust := kernel)
lemma log_10000_lt : log 10000 < 9.211 := by interval_auto (trust := kernel)
lemma log_1e8_lt : log ((10 : ℝ)^8) < 18.421 := by interval_auto (trust := kernel)
lemma log_3e10_lt : log (3 * (10 : ℝ)^10) < 24.125 := by interval_auto (trust := kernel)

private lemma log_cube_lt {x b c : ℝ} (h : log x < b) (hc : b ^ 3 ≤ c) :
    log x ^ 3 < c :=
  ((show Odd 3 by decide).strictMono_pow h).trans_le hc

lemma log_130_cube_lt : log 130 ^ 3 < 121 :=
  log_cube_lt log_130_lt (by norm_num)

lemma log_155_cube_lt : log 155 ^ 3 < 130 :=
  log_cube_lt log_155_lt (by norm_num)

lemma log_200_cube_lt : log 200 ^ 3 < 155 :=
  log_cube_lt log_200_lt (by norm_num)

lemma log_300_cube_lt : log 300 ^ 3 < 200 :=
  log_cube_lt log_300_lt (by norm_num)

lemma log_550_cube_lt : log 550 ^ 3 < 300 :=
  log_cube_lt log_550_lt (by norm_num)

lemma log_1500_cube_lt : log 1500 ^ 3 < 550 :=
  log_cube_lt log_1500_lt (by norm_num)

lemma log_10000_cube_lt : log 10000 ^ 3 < 1500 :=
  log_cube_lt log_10000_lt (by norm_num)

lemma log_1e8_cube_lt : log ((10 : ℝ)^8) ^ 3 < 10000 :=
  log_cube_lt log_1e8_lt (by norm_num)

lemma log_3e10_cube_lt : log (3 * (10 : ℝ)^10) ^ 3 < (10 : ℝ)^8 :=
  log_cube_lt log_3e10_lt (by norm_num)

/-- `e^2 < 8` (used in `FKS2`). -/
lemma exp_two_lt_eight : exp 2 < 8 := by interval_auto (trust := kernel)

/-- `e^20 ≤ 485165196` (used in `TMEEMT`). -/
lemma exp_20_le : exp 20 ≤ 485165196 := by interval_auto (trust := kernel)

/-- `10^9 ≤ e^22` (used in `TMEEMT`'s `θ`-bootstrap). -/
lemma one_e9_le_exp_22 : (1e9 : ℝ) ≤ exp 22 := by interval_auto (trust := kernel)

/-- `1 / 900000 ≤ e^{-13.5}` (used in `Ramanujan`). -/
lemma inv_900000_le_exp_neg_13_5 : (1 / 900000 : ℝ) ≤ exp (-(13.5 : ℝ)) := by interval_auto (trust := kernel)

/-- `π ≤ 3.15` (used in `Ramanujan`). -/
lemma pi_le_3_15 : π ≤ (3.15 : ℝ) := by interval_auto (trust := kernel)

end ExplicitBounds
