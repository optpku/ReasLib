/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.LogarithmicIntegral.PrimeCounting
import ReasLib.NumberTheory.ExplicitBounds.PrimeError
import LeanCert.Tactic.IntervalAuto

namespace Ramanujan

open Real Set MeasureTheory intervalIntegral Chebyshev

noncomputable def styleVal (y : ℝ) : ℝ :=
  y * (y * (y * (y * y))) *
    ((3797 / 10 : ℝ) *
      exp (log (y * (250000 / 1393353 : ℝ)) * (38 / 25 : ℝ)) *
      exp ((-189 / 100 : ℝ) * sqrt (y * (250000 / 1393353 : ℝ))))

theorem styleVal_bound {L C : ℝ}
    (haux :
      ∀ y ∈ Set.Icc L L,
        y * (y * (y * (y * y))) *
            ((3797 / 10 : ℝ) *
              exp (log (y * (250000 / 1393353 : ℝ)) * (38 / 25 : ℝ)) *
              exp ((-189 / 100 : ℝ) * sqrt (y * (250000 / 1393353 : ℝ)))) ≤
          C) :
    ∀ y ∈ Set.Icc L L, styleVal y ≤ C := by
  intro y hy
  simpa [styleVal] using haux y hy

theorem style_eq (y : ℝ) (hy : 0 < y) :
    y ^ 5 * ((379.7 : ℝ) * (y / 5.573412) ^ (1.52 : ℝ) *
      exp (-(1.89 : ℝ) * (sqrt y / sqrt (5.573412 : ℝ))))
    =
    styleVal y := by
  have hdiv : y / (1393353 / 250000 : ℝ) = y * (250000 / 1393353 : ℝ) := by field_simp
  have hposbase : 0 < y * (250000 / 1393353 : ℝ) := by positivity
  unfold styleVal
  rw [show y ^ 5 = y * (y * (y * (y * y))) by ring,
    show (379.7 : ℝ) = (3797 / 10 : ℝ) by norm_num,
    show (5.573412 : ℝ) = (1393353 / 250000 : ℝ) by norm_num, hdiv,
    rpow_def_of_pos hposbase, show (1.52 : ℝ) = (38 / 25 : ℝ) by norm_num,
    show sqrt y / sqrt (1393353 / 250000 : ℝ) = sqrt (y * (250000 / 1393353 : ℝ)) by
      rw [← sqrt_div (le_of_lt hy), hdiv],
    show (1.89 : ℝ) = (189 / 100 : ℝ) by norm_num,
    show (-(189 / 100 : ℝ)) * sqrt (y * (250000 / 1393353 : ℝ)) =
      (-189 / 100 : ℝ) * sqrt (y * (250000 / 1393353 : ℝ)) by ring]

lemma rpow_652_split {y : ℝ} (hy : 0 < y) :
    y ^ (6.52 : ℝ) = y ^ (5 : ℕ) * y ^ (1.52 : ℝ) := by
  rw [show (6.52 : ℝ) = 5 + 1.52 by norm_num, rpow_add hy]; simp

lemma sqrt_ratio_5573412 {y : ℝ} (hy : 0 ≤ y) :
    (y / 5.573412) ^ ((1 : ℝ) / 2) = sqrt y / sqrt (5.573412 : ℝ) := by
  rw [show ((1 : ℝ) / 2) = (1 / 2 : ℝ) by norm_num, ← sqrt_eq_rpow]
  rw [sqrt_div hy]

theorem not_mem_Ico_of_ge_exp3000
    {z lo hi : ℝ} (hz : z ≥ exp 3000) (hhi : hi ≤ exp 3000) :
    ¬ z ∈ Set.Ico lo hi :=
  fun hzmem => (not_lt_of_ge (le_trans hhi hz)) hzmem.2

theorem styleVal_bound_3914_1311 :
    ∀ y ∈ Set.Icc (3914 : ℝ) 3914, styleVal y ≤ (1311 : ℝ) := by
  exact styleVal_bound (L := (3914 : ℝ)) (C := (1311 : ℝ)) (by certify_bound 20 (trust := kernel))

theorem styleVal_bound_3870_1800 :
    ∀ y ∈ Set.Icc (3870 : ℝ) 3870, styleVal y ≤ (1800 : ℝ) := by
  exact styleVal_bound (L := (3870 : ℝ)) (C := (1800 : ℝ)) (by certify_bound 20 (trust := kernel))

theorem styleVal_bound_3915_13042_div_10 :
    ∀ y ∈ Set.Icc (3915 : ℝ) 3915, styleVal y ≤ (13042 / 10 : ℝ) := by
  exact
    styleVal_bound (L := (3915 : ℝ)) (C := (13042 / 10 : ℝ)) (by certify_bound 20 (trust := kernel))

theorem tail_small :
    7 * (3914 : ℝ) ^ 6 * exp (-(1957 : ℝ)) / (log 2) ^ 8 ≤ (1 : ℝ) / 1000000 := by
  have h := (show ∀ y ∈ Set.Icc (3914 : ℝ) 3914,
      7 * y ^ 6 * exp (-y / 2) / (log 2) ^ 8 ≤ (1 : ℝ) / 1000000 by
    certify_bound 20 (trust := kernel)) 3914 ⟨le_refl _, le_refl _⟩
  simpa [show (-(3914 : ℝ) / 2) = -(1957 : ℝ) by ring] using h

theorem exp_3914_poly_small :
    2 * (3914 : ℝ) ^ 6 * exp (-(3914 : ℝ)) ≤ (1 : ℝ) / 1000000 :=
  (show ∀ y ∈ Set.Icc (3914 : ℝ) 3914, 2 * y ^ 6 * exp (-y) ≤ (1 : ℝ) / 1000000 by
    certify_bound 20 (trust := kernel)) 3914 ⟨le_refl _, le_refl _⟩

theorem exp_1169_small :
    exp (-(1.89 : ℝ) * sqrt ((1169 : ℝ) / 5.573412)) ≤ (1 : ℝ) / 10000000 :=
  (show ∀ z ∈ Set.Icc (1169 : ℝ) 1169,
      exp (-(1.89 : ℝ) * sqrt (z / 5.573412)) ≤ (1 : ℝ) / 10000000 by
    certify_bound 20 (trust := kernel)) 1169 ⟨le_refl _, le_refl _⟩

theorem high_branch_aux {t c : ℝ}
    (ht : t ∈ Set.Icc (exp 1169) (exp 3870))
    (hc : c ≤ 462) :
    (log t) ^ 5 *
      (c * (log t / 5.573412) ^ (1.52 : ℝ) *
        exp (-(1.89 : ℝ) * sqrt (log t / 5.573412)))
      ≤ (100000000000000000000 : ℝ) := by
  have htpos : 0 < t := lt_of_lt_of_le (by positivity : (0 : ℝ) < exp 1169) ht.1
  have hlog_ge : (1169 : ℝ) ≤ log t := by
    have h := log_le_log (by positivity : (0 : ℝ) < exp 1169) ht.1
    simpa [log_exp] using h
  have hlog_le : log t ≤ (3870 : ℝ) := by
    have h := log_le_log htpos ht.2
    simpa [log_exp] using h
  have hlog_nonneg : 0 ≤ log t := by linarith [hlog_ge]
  have hratio_ge_one : (1 : ℝ) ≤ log t / 5.573412 := by
    have htmp : (5.573412 : ℝ) ≤ log t := by linarith [hlog_ge]
    exact (one_le_div (by positivity)).2 htmp
  have hratio_le : log t / 5.573412 ≤ (3870 : ℝ) / 5.573412 := by
    gcongr
  have hrpow_le_sq :
      (log t / 5.573412) ^ (1.52 : ℝ) ≤ (log t / 5.573412) ^ (2 : ℝ) := by
    exact rpow_le_rpow_of_exponent_le hratio_ge_one (by norm_num : (1.52 : ℝ) ≤ 2)
  have hratio_sq_le :
      (log t / 5.573412) ^ (2 : ℝ) ≤ ((3870 : ℝ) / 5.573412) ^ (2 : ℝ) := by
    exact rpow_le_rpow (by positivity) hratio_le (by positivity)
  have hexp_le :
      exp (-(1.89 : ℝ) * sqrt (log t / 5.573412)) ≤ (1 : ℝ) / 10000000 := by
    have : sqrt ((1169 : ℝ) / 5.573412) ≤ sqrt (log t / 5.573412) :=
      sqrt_le_sqrt (by gcongr)
    have : (-(1.89 : ℝ)) * sqrt (log t / 5.573412) ≤
        (-(1.89 : ℝ)) * sqrt ((1169 : ℝ) / 5.573412) := by nlinarith
    exact le_trans (by simpa [mul_comm, mul_left_comm, mul_assoc] using exp_le_exp.mpr this)
      exp_1169_small
  have hlog5_le : (log t) ^ 5 ≤ (3870 : ℝ) ^ 5 := pow_le_pow_left₀ hlog_nonneg hlog_le 5
  calc
    (log t) ^ 5 *
      (c * (log t / 5.573412) ^ (1.52 : ℝ) *
        exp (-(1.89 : ℝ) * sqrt (log t / 5.573412)))
      ≤ (log t) ^ 5 * (462 * (log t / 5.573412) ^ (2 : ℝ) * ((1 : ℝ) / 10000000)) := by
      gcongr
    _ ≤ (3870 : ℝ) ^ 5 * (462 * (((3870 : ℝ) / 5.573412) ^ (2 : ℝ)) * ((1 : ℝ) / 10000000)) := by
      gcongr
    _ ≤ (100000000000000000000 : ℝ) := by
      norm_num

theorem branch3_aux {t : ℝ} (ht : t ∈ Set.Ico (exp 58) (exp 1169)) :
    (log t) ^ 5 *
      (sqrt (8 / (17 * Real.pi)) * (log t / 6.455) ^ ((1 : ℝ) / 4) *
        exp (-sqrt (log t / 6.455)))
      ≤ (100000000000000000000 : ℝ) := by
  have htpos : 0 < t := lt_of_lt_of_le (by positivity : (0 : ℝ) < exp 58) ht.1
  have hlog_ge : (58 : ℝ) ≤ log t := by
    have h := log_le_log (by positivity : (0 : ℝ) < exp 58) ht.1
    simpa [log_exp] using h
  have hlog_le : log t ≤ (1169 : ℝ) := by
    have h := log_le_log htpos (le_of_lt ht.2)
    simpa [log_exp] using h
  have hlog_nonneg : 0 ≤ log t := by linarith [hlog_ge]
  have hsqrt_le_one : sqrt (8 / (17 * Real.pi)) ≤ (1 : ℝ) :=
    (sqrt_le_iff).2 ⟨by norm_num,
      (div_le_iff₀ (by positivity : (0 : ℝ) < 17 * Real.pi)).2
        (by simpa using show (8 : ℝ) ≤ 17 * Real.pi by nlinarith [Real.pi_gt_three])⟩
  have hbase_ge_one : (1 : ℝ) ≤ log t / 6.455 := by
    have : (6.455 : ℝ) ≤ log t := by linarith [hlog_ge]
    exact (one_le_div (by positivity)).2 this
  have hrpow_le_base :
      (log t / 6.455) ^ ((1 : ℝ) / 4) ≤ (log t / 6.455) ^ (1 : ℝ) := by
    exact Real.rpow_le_rpow_of_exponent_le hbase_ge_one (by norm_num)
  have hrpow_le : (log t / 6.455) ^ ((1 : ℝ) / 4) ≤ log t / 6.455 := by
    simpa using hrpow_le_base
  have hexp_le_one : exp (-sqrt (log t / 6.455)) ≤ 1 := by
    have harg : -sqrt (log t / 6.455) ≤ 0 := by
      nlinarith [sqrt_nonneg (log t / 6.455)]
    exact exp_le_one_iff.mpr harg
  have hlog5_le : (log t) ^ 5 ≤ (1169 : ℝ) ^ 5 := by
    exact pow_le_pow_left₀ hlog_nonneg hlog_le 5
  have hratio_le : log t / 6.455 ≤ (1169 : ℝ) / 6.455 := by
    gcongr
  calc
    (log t) ^ 5 *
      (sqrt (8 / (17 * Real.pi)) * (log t / 6.455) ^ ((1 : ℝ) / 4) *
        exp (-sqrt (log t / 6.455)))
      ≤ (log t) ^ 5 * (1 * (log t / 6.455) * 1) := by
      gcongr
    _ ≤ (1169 : ℝ) ^ 5 * (1 * ((1169 : ℝ) / 6.455) * 1) := by
      gcongr
    _ ≤ (100000000000000000000 : ℝ) := by
      norm_num

theorem exp_neg44_small :
    exp (-(44 : ℝ)) ≤ (1 : ℝ) / 1000000000000000000 :=
  (show ∀ z ∈ Set.Icc (44 : ℝ) 44,
      exp (-z) ≤ (1 : ℝ) / 1000000000000000000 by certify_bound 20 (trust := kernel)) 44 ⟨le_refl _, le_refl _⟩

theorem exp_neg1979_small :
    exp (-(1979 : ℝ))
      ≤ (1 : ℝ) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  (show ∀ z ∈ Set.Icc (1979 : ℝ) 1979, exp (-z)
      ≤ (1 : ℝ) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000 by
    certify_bound 20 (trust := kernel)) 1979 ⟨le_refl _, le_refl _⟩

theorem inv_log2_pow8_le_1000 : 1 / (log 2) ^ 8 ≤ (1000 : ℝ) := by
  have hhalf : (1 / 2 : ℝ) ≤ log 2 :=
    (show ∀ z ∈ Set.Icc (2 : ℝ) 2, (1 / 2 : ℝ) ≤ log z by certify_bound 20 (trust := kernel))
      2 ⟨le_refl _, le_refl _⟩
  calc 1 / (log 2) ^ 8
      ≤ 1 / (1 / 2 : ℝ) ^ 8 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hhalf 8)
    _ ≤ (1000 : ℝ) := by norm_num

theorem low_contrib_le_three_tenths :
    (3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) *
      (exp (-(44 : ℝ)) / (3870 : ℝ) ^ 7
        + 7 * (exp (-(1979 : ℝ)) / (log 2) ^ 8
          + (2 : ℝ) ^ 8 * exp (-(44 : ℝ)) / (3870 : ℝ) ^ 8))
      ≤ (3 : ℝ) / 10 := by
  have hAcoeff :
      (3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) / (3870 : ℝ) ^ 7 ≤
        (30000000000000000 : ℝ) := by
    norm_num
  have hCcoeff :
      (3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) * (7 * (2 : ℝ) ^ 8) / (3870 : ℝ) ^ 8
        ≤ (20000000000000000 : ℝ) := by
    norm_num
  have hBcoeff0 :
      (3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) * 7 ≤
        (30000000000000000000000000000000000000000000 : ℝ) := by
    norm_num
  have hA :
      (3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) * exp (-(44 : ℝ)) / (3870 : ℝ) ^ 7 ≤
        (1 : ℝ) / 20 := by
    rw [show (3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) * exp (-(44 : ℝ)) / (3870 : ℝ) ^ 7
        = ((3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) / (3870 : ℝ) ^ 7) *
            exp (-(44 : ℝ)) by ring]
    exact le_trans (mul_le_mul hAcoeff exp_neg44_small (by positivity) (by positivity))
      (by norm_num)
  have hC :
      (3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) *
        (7 * (2 : ℝ) ^ 8) * exp (-(44 : ℝ)) / (3870 : ℝ) ^ 8 ≤ (1 : ℝ) / 20 := by
    rw [show (3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) *
          (7 * (2 : ℝ) ^ 8) * exp (-(44 : ℝ)) / (3870 : ℝ) ^ 8
        = ((3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) * (7 * (2 : ℝ) ^ 8) /
              (3870 : ℝ) ^ 8) * exp (-(44 : ℝ)) by ring]
    exact le_trans (mul_le_mul hCcoeff exp_neg44_small (by positivity) (by positivity))
      (by norm_num)
  have hB :
      (3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) * 7 *
        (exp (-(1979 : ℝ)) / (log 2) ^ 8) ≤ (1 : ℝ) / 20 := by
    have hBcoeff :
        (3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) * 7 / (log 2) ^ 8
          ≤ (30000000000000000000000000000000000000000000 : ℝ) * 1000 := by
      rw [show (3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) * 7 / (log 2) ^ 8
          = ((3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) * 7) * (1 / (log 2) ^ 8) by ring]
      exact le_trans (mul_le_mul_of_nonneg_left inv_log2_pow8_le_1000 (by positivity))
        (mul_le_mul_of_nonneg_right hBcoeff0 (by positivity))
    rw [show (3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) * 7 *
          (exp (-(1979 : ℝ)) / (log 2) ^ 8)
        = ((3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) * 7 / (log 2) ^ 8) *
            exp (-(1979 : ℝ)) by ring]
    exact le_trans (mul_le_mul hBcoeff exp_neg1979_small (by positivity) (by positivity))
      (by norm_num)
  have hrewrite_main :
      (3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) *
        (exp (-(44 : ℝ)) / (3870 : ℝ) ^ 7
          + 7 * (exp (-(1979 : ℝ)) / (log 2) ^ 8
            + (2 : ℝ) ^ 8 * exp (-(44 : ℝ)) / (3870 : ℝ) ^ 8))
      = (3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) * exp (-(44 : ℝ)) / (3870 : ℝ) ^ 7
        + (3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) * 7 *
            (exp (-(1979 : ℝ)) / (log 2) ^ 8)
        + (3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) *
            (7 * (2 : ℝ) ^ 8) * exp (-(44 : ℝ)) / (3870 : ℝ) ^ 8 := by
    ring
  rw [hrewrite_main]
  nlinarith [hA, hB, hC]

theorem sqrt_exp_3870 : sqrt (exp (3870 : ℝ)) = exp (1935 : ℝ) := by
  rw [show (3870 : ℝ) = 1935 + 1935 by norm_num, exp_add, sqrt_mul (by positivity)]
  nlinarith [Real.sq_sqrt (show 0 ≤ exp (1935 : ℝ) by positivity)]

theorem low_contrib_raw_le_three_tenths :
    (3914 : ℝ) ^ 6 / exp (3914 : ℝ) *
      ((100000000000000000720 : ℝ) *
        (exp (3870 : ℝ) / (3870 : ℝ) ^ 7
          + 7 *
            (sqrt (exp (3870 : ℝ)) / (log 2) ^ 8
              + (2 : ℝ) ^ 8 * exp (3870 : ℝ) / (3870 : ℝ) ^ 8)))
      ≤ (3 : ℝ) / 10 := by
  have h44 : exp (3870 : ℝ) / exp (3914 : ℝ) = exp (-(44 : ℝ)) := by
    have h := (exp_sub (3870 : ℝ) (3914 : ℝ)).symm
    simpa [show (3870 : ℝ) - 3914 = (-(44 : ℝ)) by norm_num] using h
  have h1979 : exp (1935 : ℝ) / exp (3914 : ℝ) = exp (-(1979 : ℝ)) := by
    have h := (exp_sub (1935 : ℝ) (3914 : ℝ)).symm
    simpa [show (1935 : ℝ) - 3914 = (-(1979 : ℝ)) by norm_num] using h
  rw [sqrt_exp_3870]
  have hrewrite :
      (3914 : ℝ) ^ 6 / exp (3914 : ℝ) *
          ((100000000000000000720 : ℝ) *
            (exp (3870 : ℝ) / (3870 : ℝ) ^ 7
              + 7 *
                (exp (1935 : ℝ) / (log 2) ^ 8
                  + (2 : ℝ) ^ 8 * exp (3870 : ℝ) / (3870 : ℝ) ^ 8)))
        = (3914 : ℝ) ^ 6 * (100000000000000000720 : ℝ) *
            (exp (-(44 : ℝ)) / (3870 : ℝ) ^ 7
              + 7 * (exp (-(1979 : ℝ)) / (log 2) ^ 8
                + (2 : ℝ) ^ 8 * exp (-(44 : ℝ)) / (3870 : ℝ) ^ 8)) := by
    rw [← h44, ← h1979]
    field_simp
  rw [hrewrite]
  exact low_contrib_le_three_tenths

theorem exp_23_gt_4e9 : (4000000000 : ℝ) < exp (23 : ℝ) :=
  (show ∀ y ∈ Set.Icc (23 : ℝ) 23, (4000000000 : ℝ) < exp y by certify_bound 20 (trust := kernel))
    23 ⟨le_refl _, le_refl _⟩

theorem exp_8_lt_3914 : exp (8 : ℝ) < (3914 : ℝ) :=
  (show ∀ y ∈ Set.Icc (8 : ℝ) 8, exp y < (3914 : ℝ) by certify_bound 20 (trust := kernel))
    8 ⟨le_refl _, le_refl _⟩

@[blueprint
  "ramanujan-pi-bounds"
  (title := "Upper and lower bounds for the prime-counting function")
  (statement := /-- Suppose $x\geq 2$ and $|\theta(t)-t|\log^5 t\leq t a(t)$
for $2\leq t\leq x$. Then
$$
\left|\pi(x)-\frac{x}{\log x}-\int_2^x\frac{dt}{\log^2t}\right|
\leq a(x)\frac{x}{\log^6 x}+\int_2^x\frac{a(t)}{\log^7t}\,dt.
$$
This combines both bounds in \cite[\S 5]{PT2021}, discussions 987 and 989. -/)
  (proof := /-- Apply Lemma \ref{pi-error-identity} and the triangle inequality. -/)
  (latexEnv := "sublemma")
  (discussion := 987)]
theorem pi_bounds (a : ℝ → ℝ) {x : ℝ} (hx : 2 ≤ x)
    (hθ : ∀ t ∈ Icc 2 x, |θ t - t| * log t ^ 5 ≤ t * a t)
    (ha : IntegrableOn (fun t ↦ a t / log t ^ 7) (Icc 2 x) volume) :
    x / log x - a x * x / log x ^ 6 + (∫ t in Icc 2 x, 1 / log t ^ 2) -
        (∫ t in Icc 2 x, a t / log t ^ 7) ≤ pi x ∧
    pi x ≤ x / log x + a x * x / log x ^ 6 + (∫ t in Icc 2 x, 1 / log t ^ 2) +
        (∫ t in Icc 2 x, a t / log t ^ 7) := by
  have h : |pi x - (x / log x + ∫ t in Icc 2 x, 1 / log t ^ 2)| ≤
      a x * x / log x ^ 6 + ∫ t in Icc 2 x, a t / log t ^ 7 :=
    abs_primeCounting_sub_le (k := 5) hx hθ ha
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

@[blueprint
  "log-7-int-bound"
  (title := "Ramanujan's explicit error with a uniform majorant")
  (statement := /-- For $x\geq 2$, the error term in Lemma \ref{ramanujan-pi-bounds}
for constant $a(t)=A\geq 0$ is bounded above by
$$A\left(\frac{x}{\log^6 x}+\frac{x}{\log^7 x}
   + 7 \left(\frac{\sqrt{x}}{\log^8 2}+\frac{2^8 x}{\log^8 x}\right)\right).$$
See \cite[Section 2.3]{dudek-platt}. -/)
  (proof := /-- Integrate $1/\log^7 t$ by parts and estimate the remaining
integral of $1/\log^8 t$ by splitting at $\max(2,\sqrt x)$. -/)
  (latexEnv := "lemma")
  (discussion := 988)]
theorem abs_pi_sub_le {A x : ℝ} (hA : 0 ≤ A) (hx : 2 ≤ x)
    (hθ : ∀ t ∈ Icc 2 x, |θ t - t| * log t ^ 5 ≤ t * A) :
    |pi x - (x / log x + ∫ t in Icc 2 x, 1 / log t ^ 2)| ≤
      A * (x / log x ^ 6 + x / log x ^ 7 +
        7 * (√x / log 2 ^ 8 + 2 ^ 8 * x / log x ^ 8)) := by
  have ha := integrableOn_const_div_log_pow A 7 (by norm_num) hx
  have h : |pi x - (x / log x + ∫ t in Icc 2 x, 1 / log t ^ 2)| ≤
      A * x / log x ^ 6 + ∫ t in Icc 2 x, A / log t ^ 7 :=
    abs_primeCounting_sub_le (a := fun _ ↦ A) (k := 5) hx hθ ha
  refine h.trans ?_
  rw [add_assoc, mul_add, ← mul_div_assoc]
  exact add_le_add le_rfl (integral_div_log_pow_le 7 (f := fun _ ↦ A) (by norm_num)
    hx hA ha (fun _ _ ↦ le_rfl))

namespace Calculations

theorem a_exp_upper_of
    {a : ℝ → ℝ}
    (ha_eq_admissible_ge_3000 :
      ∀ {z : ℝ}, z ≥ exp 3000 →
        a z = PrimeError.admissible (379.7 * 5.573412 ^ 5) 6.52 1.89 5.573412 z)
    {L C : ℝ}
    (hL : 3000 ≤ L)
    (hpow5 : (5.573412 : ℝ) ^ (5 : ℕ) * ((L / 5.573412) ^ (5 : ℕ)) = L ^ (5 : ℕ))
    (haux : ∀ y ∈ Set.Icc L L, styleVal y ≤ C) :
    a (exp L) ≤ C := by
  have hLpos : 0 < L := by linarith
  rw [ha_eq_admissible_ge_3000 (z := exp L) (exp_le_exp.mpr hL)]
  unfold PrimeError.admissible
  rw [log_exp, rpow_652_split (by positivity : 0 < L / 5.573412),
    sqrt_ratio_5573412 (y := L) hLpos.le]
  let A : ℝ := (L / 5.573412) ^ (1.52 : ℝ)
  let E : ℝ := exp (-(1.89 : ℝ) * (sqrt L / sqrt (5.573412 : ℝ)))
  have hrewrite :
      (379.7 * 5.573412 ^ 5) * ((L / 5.573412) ^ 5 * A) * E
      = L ^ 5 * ((379.7 : ℝ) * A * E) := by
    calc
      (379.7 * 5.573412 ^ 5) * ((L / 5.573412) ^ 5 * A) * E
          = (5.573412 ^ 5 * (L / 5.573412) ^ 5) * ((379.7 : ℝ) * A * E) := by
              ring
      _ = L ^ 5 * ((379.7 : ℝ) * A * E) := by rw [hpow5]
  rw [hrewrite, style_eq L hLpos]
  exact haux L ⟨le_rfl, le_rfl⟩

theorem sqrt_exp_3914 : sqrt (exp (3914 : ℝ)) = exp (1957 : ℝ) := by
  rw [show (3914 : ℝ) = 1957 + 1957 by norm_num, exp_add, sqrt_mul (by positivity)]
  nlinarith [Real.sq_sqrt (show 0 ≤ exp (1957 : ℝ) by positivity)]

theorem B_le_small_of
    {xₐ : ℝ}
    (hxₐ : xₐ = exp (3914 : ℝ)) :
    1 / log xₐ + 7 * 2 ^ 8 / log xₐ ^ 2
      + 7 * log xₐ ^ 6 / (sqrt xₐ * (log 2) ^ 8)
      ≤ (3 : ℝ) / 8000 := by
  rw [hxₐ, log_exp, sqrt_exp_3914]
  have htail : 7 * (3914 : ℝ) ^ 6 / (exp (1957 : ℝ) * (log 2) ^ 8) ≤ (1 : ℝ) / 1000000 := by
    rw [show 7 * (3914 : ℝ) ^ 6 / (exp (1957 : ℝ) * (log 2) ^ 8) =
      7 * (3914 : ℝ) ^ 6 * exp (-(1957 : ℝ)) / (log 2) ^ 8 by
      field_simp [(show (0 : ℝ) < exp (1957 : ℝ) by positivity).ne']
      rw [show (1 : ℝ) = exp (1957 : ℝ) * exp (-(1957 : ℝ)) by rw [← exp_add]; norm_num]]
    exact tail_small
  linarith [htail, show (1 / (3914 : ℝ) + 7 * 2 ^ 8 / (3914 : ℝ) ^ 2 +
    (1 : ℝ) / 1000000) ≤ (3 : ℝ) / 8000 by norm_num]

theorem C3_le_one_of
    {xₐ : ℝ}
    (hxₐ : xₐ = exp (3914 : ℝ)) :
    2 * log xₐ ^ 6 / xₐ * ∑ k ∈ Finset.Icc 1 5, (k.factorial : ℝ) / log 2 ^ (k + 1)
      ≤ (1 : ℝ) := by
  rw [hxₐ, log_exp]
  simp only [Nat.reduceAdd, Nat.one_le_ofNat, Finset.sum_Icc_succ_top, Finset.Icc_self,
    Finset.sum_singleton, Nat.factorial, Nat.succ_eq_add_one, zero_add, mul_one, Nat.cast_one,
    one_div, Nat.cast_ofNat, Nat.reduceMul]
  have hA : 2 * (3914 : ℝ) ^ 6 * exp (-(3914 : ℝ)) ≤ (1 : ℝ) / 1000000 := exp_3914_poly_small
  let u : ℝ := (log 2)⁻¹
  have hu_le : u ≤ (2 : ℝ) := by
    dsimp [u]
    have hhalf : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hhalf
    simpa [one_div] using h
  have hB :
      ((log 2 ^ 2)⁻¹ + 2 / log 2 ^ 3 + 6 / log 2 ^ 4 + 24 / log 2 ^ 5 + 120 / log 2 ^ 6) ≤ (9000 : ℝ) := by
    rw [show ((log 2 ^ 2)⁻¹ + 2 / log 2 ^ 3 + 6 / log 2 ^ 4 + 24 / log 2 ^ 5 + 120 / log 2 ^ 6)
        = u ^ 2 + 2 * u ^ 3 + 6 * u ^ 4 + 24 * u ^ 5 + 120 * u ^ 6 by dsimp [u]; ring_nf]
    exact le_trans (show u ^ 2 + 2 * u ^ 3 + 6 * u ^ 4 + 24 * u ^ 5 + 120 * u ^ 6
        ≤ 2 ^ 2 + 2 * 2 ^ 3 + 6 * 2 ^ 4 + 24 * 2 ^ 5 + 120 * 2 ^ 6 by gcongr) (by norm_num)
  rw [show 2 * (3914 : ℝ) ^ 6 / exp (3914 : ℝ)
      = 2 * (3914 : ℝ) ^ 6 * exp (-(3914 : ℝ)) by
    field_simp; rw [show (1 : ℝ) = exp (3914 : ℝ) * exp (-(3914 : ℝ)) by rw [← exp_add]; norm_num]]
  exact le_trans (mul_le_mul hA hB (by positivity) (by positivity)) (by norm_num)

/-- The weighted integral only needs bounds on the two subintervals.
Monotonicity beyond exp 3000 is one way to obtain the second bound. -/
theorem C1_le_one_of {a : ℝ → ℝ}
    (ha_int : IntegrableOn (fun t ↦ a t / log t ^ 7) (Icc 2 (exp 3914)) volume)
    (ha_low : ∀ t ∈ Icc 2 (exp 3870), a t ≤ (100000000000000000000 : ℝ))
    (ha_high : ∀ t ∈ Icc (exp 3870) (exp 3914), a t ≤ (1800 : ℝ)) :
    log (exp 3914) ^ 6 / exp 3914 *
      ∫ t in Icc 2 (exp 3914), (720 + a t) / log t ^ 7 ≤ (1 : ℝ) := by
  have h₂ : 2 ≤ exp 3870 := by linarith only [add_one_le_exp (3870 : ℝ)]
  have h₃ : exp 3870 ≤ exp 3914 := exp_le_exp.mpr (by norm_num)
  let f : ℝ → ℝ := fun t ↦ (720 + a t) / log t ^ 7
  have hf : IntegrableOn f (Icc 2 (exp 3914)) volume := by
    simpa only [IntegrableOn, f, add_div] using!
      (integrableOn_const_div_log_pow 720 7 (by norm_num) (h₂.trans h₃)).add ha_int
  change log (exp 3914) ^ 6 / exp 3914 * (∫ t in Icc 2 (exp 3914), f t) ≤ 1
  have hlo := hf.mono_set (Icc_subset_Icc_right h₃)
  have hhi := hf.mono_set (Icc_subset_Icc_left h₂)
  have hsplit := (integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le h₂).mpr hlo)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le h₃).mpr hhi)).symm
  simp only [integral_of_le h₂, integral_of_le h₃, integral_of_le (h₂.trans h₃),
    ← integral_Icc_eq_integral_Ioc] at hsplit
  rw [hsplit, log_exp, mul_add]
  refine (add_le_add (b := (3 : ℝ) / 10) (d := (7 : ℝ) / 10) ?_ ?_).trans (by norm_num)
  · have hl := integral_div_log_pow_le 7 (a := 2) (b := exp 3870)
      (f := fun t ↦ 720 + a t) (A := 100000000000000000720) (by norm_num) h₂
      (by norm_num) hlo
      (fun t ht ↦ by linarith only [ha_low t ht])
    rw [log_exp] at hl
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans low_contrib_raw_le_three_tenths
  · have hhigh : (∫ t in Icc (exp 3870) (exp 3914), f t) ≤
        (2520 : ℝ) / 3870 ^ 7 * exp 3914 := by
      refine (setIntegral_mono_on hhi
        (g := fun _ ↦ (2520 : ℝ) / 3870 ^ 7) (integrableOn_const (by simp))
        measurableSet_Icc ?_).trans ?_
      · intro t ht
        have hl : 3870 ≤ log t := by
          simpa only [log_exp] using log_le_log (exp_pos _) ht.1
        exact (div_le_div_of_nonneg_right (by linarith only [ha_high t ht] : 720 + a t ≤ 2520)
          (pow_nonneg (by linarith only [hl] : 0 ≤ log t) 7)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (pow_le_pow_left₀ (by norm_num) hl 7))
      · rw [integral_Icc_eq_integral_Ioc, ← integral_of_le h₃, intervalIntegral.integral_const,
          smul_eq_mul, mul_comm]
        gcongr
        exact sub_le_self _ (exp_pos _).le
    refine (mul_le_mul_of_nonneg_left hhigh (by positivity)).trans ?_
    field_simp
    norm_num

theorem m_upper_from_bounds
    {a_xa C1 C2 C3 B : ℝ}
    (hax0 : 0 ≤ a_xa) (hC3 : 0 ≤ C3) (hB0 : 0 ≤ B)
    (hC2abs : |C2| ≤ C1) (hC1 : C1 ≤ (1 : ℝ)) :
    120 - a_xa - (C2 + C3) - a_xa * B ≤ (121 : ℝ) := by
  have : -(C2 + C3) ≤ |C2| :=
    le_trans (by linarith : -(C2 + C3) ≤ -C2) (by nlinarith [neg_abs_le C2])
  nlinarith [hax0, hC3, hB0, hC2abs, hC1]

theorem M_nonneg_from_bounds
    {a_xa a_exa C1 B : ℝ}
    (hax0 : 0 ≤ a_xa)
    (haex0 : 0 ≤ a_exa)
    (hC10 : 0 ≤ C1)
    (hB0 : 0 ≤ B) :
    0 ≤ 120 + a_exa + C1 + (720 + a_xa) * B := by
  nlinarith [hax0, haex0, hC10, hB0]

theorem M_upper_from_bounds
    {a_xa a_exa C1 B : ℝ}
    (hax0 : 0 ≤ a_xa) (hC1 : C1 ≤ (1 : ℝ))
    (hax : a_xa ≤ (1311 : ℝ)) (haex : a_exa ≤ (13042 / 10 : ℝ))
    (hB : B ≤ (3 : ℝ) / 8000) :
    120 + a_exa + C1 + (720 + a_xa) * B ≤ (1426 : ℝ) := by
  have : (720 + a_xa) * B ≤ (2031 : ℝ) * ((3 : ℝ) / 8000) :=
    le_trans (mul_le_mul_of_nonneg_left hB (by linarith))
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  nlinarith [hC1, haex]

theorem m_lower_from_bounds
    {a_xa C1 C2 C3 B : ℝ}
    (hax0 : 0 ≤ a_xa) (hax : a_xa ≤ (1311 : ℝ))
    (hC1 : C1 ≤ (1 : ℝ)) (hC2abs : |C2| ≤ C1)
    (hC3 : C3 ≤ (1 : ℝ)) (hB : B ≤ (3 : ℝ) / 8000) :
    (-1194 : ℝ) ≤ 120 - a_xa - (C2 + C3) - a_xa * B := by
  have hC2le : C2 ≤ (1 : ℝ) := (abs_le.mp (le_trans hC2abs hC1)).2
  have : a_xa * B ≤ (1311 : ℝ) * ((3 : ℝ) / 8000) :=
    le_trans (mul_le_mul_of_nonneg_left hB hax0)
      (mul_le_mul_of_nonneg_right hax (by positivity))
  nlinarith

end Calculations

end Ramanujan
