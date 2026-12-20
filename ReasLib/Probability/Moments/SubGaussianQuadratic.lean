/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import ReasLib.Probability.Moments.SubGaussian

import ReasLib.MeasureTheory.Measure.Measurability
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic moments of sub-Gaussian variables

Even moment estimates give explicit exponential bounds and integrability radii for
squares, centered squares, and products of independent sub-Gaussian variables.
-/

public section

open MeasureTheory Real
open scoped BigOperators NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The pushforward law of a sub-Gaussian variable satisfies the same MGF bound. -/
theorem HasSubgaussianMGF.id_map {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) :
    HasSubgaussianMGF id c (μ.map X) :=
  (HasSubgaussianMGF.id_map_iff h.aemeasurable).2 h

/-- A two-sided exponential consequence of a sub-Gaussian MGF bound. -/
lemma integral_cosh_mul_le_of_hasSubgaussianMGF {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) (t : ℝ) :
    ∫ ω, cosh (t * X ω) ∂μ ≤ exp ((c : ℝ) * t ^ 2 / 2) := by
  have hint_pos : Integrable (fun ω => exp (t * X ω)) μ :=
    h.integrable_exp_mul t
  have hint_neg : Integrable (fun ω => exp (-(t * X ω))) μ := by
    convert h.integrable_exp_mul (-t) using 1
    ext ω
    ring_nf
  have h_eq :
      ∫ ω, cosh (t * X ω) ∂μ =
        (mgf X μ t + mgf X μ (-t)) / 2 := by
    calc ∫ ω, cosh (t * X ω) ∂μ
        = ∫ ω, (exp (t * X ω) + exp (-(t * X ω))) / 2 ∂μ := by
          apply integral_congr_ae
          filter_upwards with ω
          rw [Real.cosh_eq]
      _ = (∫ ω, exp (t * X ω) + exp (-(t * X ω)) ∂μ) / 2 := by
          rw [integral_div]
      _ = (mgf X μ t + mgf X μ (-t)) / 2 := by
          rw [integral_add hint_pos hint_neg]
          simp [mgf]
  rw [h_eq]
  have hpos_le : mgf X μ t ≤ exp ((c : ℝ) * t ^ 2 / 2) :=
    h.mgf_le t
  have hneg_le : mgf X μ (-t) ≤ exp ((c : ℝ) * t ^ 2 / 2) := by
    simpa [sq] using h.mgf_le (-t)
  nlinarith [hpos_le, hneg_le]

/-- Each nonnegative Taylor term of `cosh` is bounded by `cosh` itself. -/
private lemma cosh_taylor_term_le (y : ℝ) (m : ℕ) :
    y ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ≤ cosh y := by
  rw [Real.cosh_eq_tsum]
  have hs := (Real.hasSum_cosh y).summable
  have hnonneg : ∀ n : ℕ, 0 ≤ y ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) := by
    intro n
    exact div_nonneg (Even.pow_nonneg (even_two.mul_right n) y)
      (Nat.cast_nonneg (Nat.factorial (2 * n)))
  have hsingle :=
    hs.sum_le_tsum ({m} : Finset ℕ) (fun n _ => hnonneg n)
  simpa using hsingle

/-- Sub-Gaussian MGF control bounds every integrated even Taylor term. -/
private lemma integral_even_taylor_term_le_of_hasSubgaussianMGF {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (t : ℝ) (m : ℕ) :
    ∫ ω, (t * X ω) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ∂μ
      ≤ exp ((c : ℝ) * t ^ 2 / 2) := by
  have hint_pos : Integrable (fun ω => exp (t * X ω)) μ :=
    h.integrable_exp_mul t
  have hint_neg : Integrable (fun ω => exp (-(t * X ω))) μ := by
    convert h.integrable_exp_mul (-t) using 1
    ext ω
    ring_nf
  have hterm_int :
      Integrable (fun ω => (t * X ω) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) μ := by
    have hpow :
        Integrable (fun ω => (t * X ω) ^ (2 * m)) μ := by
      exact integrable_pow_of_integrable_exp_mul
        (X := fun ω => t * X ω) (t := 1) one_ne_zero
        (by
          convert hint_pos using 1
          ext ω
          ring_nf)
        (by
          convert hint_neg using 1
          ext ω
          ring_nf)
        (2 * m)
    exact hpow.div_const _
  have hcosh_int : Integrable (fun ω => cosh (t * X ω)) μ := by
    have hsum : Integrable (fun ω => exp (t * X ω) + exp (-(t * X ω))) μ :=
      hint_pos.add hint_neg
    convert hsum.div_const 2 using 1
    ext ω
    rw [Real.cosh_eq]
  calc ∫ ω, (t * X ω) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ∂μ
      ≤ ∫ ω, cosh (t * X ω) ∂μ := by
        exact integral_mono_ae hterm_int hcosh_int
          (ae_of_all _ fun ω => cosh_taylor_term_le (t * X ω) m)
    _ ≤ exp ((c : ℝ) * t ^ 2 / 2) :=
        integral_cosh_mul_le_of_hasSubgaussianMGF h t

/-- Even moment bound obtained from sub-Gaussian MGF control at an arbitrary scale. -/
lemma integral_even_power_le_of_hasSubgaussianMGF {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∫ ω, X ω ^ (2 * m) ∂μ
      ≤ (Nat.factorial (2 * m) : ℝ) / s ^ (2 * m) *
        exp ((c : ℝ) * s ^ 2 / 2) := by
  have hle := integral_even_taylor_term_le_of_hasSubgaussianMGF h s m
  have hscale :
      ∫ ω, (s * X ω) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ∂μ =
        (s ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
          ∫ ω, X ω ^ (2 * m) ∂μ := by
    calc ∫ ω, (s * X ω) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ∂μ
        = ∫ ω, (s ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
            X ω ^ (2 * m) ∂μ := by
          apply integral_congr_ae
          filter_upwards with ω
          rw [mul_pow]
          ring
      _ = (s ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
          ∫ ω, X ω ^ (2 * m) ∂μ := by
          rw [integral_const_mul]
  rw [hscale] at hle
  have hcoef_pos :
      0 < s ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := by
    positivity
  have hbound :
      ∫ ω, X ω ^ (2 * m) ∂μ
        ≤ exp ((c : ℝ) * s ^ 2 / 2) /
          (s ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := by
    rw [le_div_iff₀ hcoef_pos]
    nlinarith [hle]
  calc ∫ ω, X ω ^ (2 * m) ∂μ
      ≤ exp ((c : ℝ) * s ^ 2 / 2) /
          (s ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := hbound
    _ = (Nat.factorial (2 * m) : ℝ) / s ^ (2 * m) *
        exp ((c : ℝ) * s ^ 2 / 2) := by
        field_simp [ne_of_gt hs, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))]

/-- Pointwise power-series expansion of `exp (θ x²)`. -/
private lemma exp_mul_sq_eq_tsum (θ x : ℝ) :
    exp (θ * x ^ 2) =
      ∑' m : ℕ, θ ^ m * x ^ (2 * m) / (Nat.factorial m : ℝ) := by
  rw [show exp (θ * x ^ 2) = ∑' m : ℕ, (θ * x ^ 2) ^ m / (Nat.factorial m : ℝ) by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]]
  congr with m
  rw [mul_pow, ← pow_mul]

/-- A factorial estimate used to sum the square-exponential moment series. -/
private lemma factorial_two_mul_div_factorial_le_succ_pow (m : ℕ) :
    (Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ) ≤
      ((2 * m + 1 : ℕ) : ℝ) ^ m := by
  have hnat : Nat.factorial (2 * m) ≤ (2 * m + 1) ^ m * Nat.factorial m := by
    calc Nat.factorial (2 * m)
        ≤ (2 * m) ^ m * Nat.factorial m := Nat.factorial_two_mul_le m
      _ ≤ (2 * m + 1) ^ m * Nat.factorial m := by
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) m)
  have hfac_pos : 0 < (Nat.factorial m : ℝ) := by positivity
  rw [div_le_iff₀ hfac_pos]
  exact_mod_cast hnat

/-- A geometric bound for each integrated square-exponential Taylor term. -/
private lemma integral_exp_sq_series_term_le_of_hasSubgaussianMGF {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ : ℝ} (hθ : 0 ≤ θ) (m : ℕ) :
    ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ
      ≤ exp 1 * (θ * ((c : ℝ) + 1) * exp 1) ^ m := by
  let q : ℝ := ((2 * m + 1 : ℕ) : ℝ) / ((c : ℝ) + 1)
  let s : ℝ := sqrt q
  have hc1_pos : 0 < (c : ℝ) + 1 := by positivity
  have hq_pos : 0 < q := by
    dsimp [q]
    positivity
  have hq_nonneg : 0 ≤ q := hq_pos.le
  have hs_pos : 0 < s := by
    dsimp [s]
    exact sqrt_pos.mpr hq_pos
  have hs_pow : s ^ (2 * m) = q ^ m := by
    dsimp [s]
    rw [pow_mul, sq_sqrt hq_nonneg]
  have hs_sq : s ^ 2 = q := by
    dsimp [s]
    rw [sq_sqrt hq_nonneg]
  have hmoment := integral_even_power_le_of_hasSubgaussianMGF h hs_pos m
  have hterm_eq :
      ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ =
        (θ ^ m / (Nat.factorial m : ℝ)) * ∫ ω, X ω ^ (2 * m) ∂μ := by
    calc ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ
        = ∫ ω, (θ ^ m / (Nat.factorial m : ℝ)) * X ω ^ (2 * m) ∂μ := by
          apply integral_congr_ae
          filter_upwards with ω
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
      _ = (θ ^ m / (Nat.factorial m : ℝ)) * ∫ ω, X ω ^ (2 * m) ∂μ := by
          rw [integral_const_mul]
  rw [hterm_eq]
  have hcoef_nonneg : 0 ≤ θ ^ m / (Nat.factorial m : ℝ) := by
    positivity
  calc (θ ^ m / (Nat.factorial m : ℝ)) * ∫ ω, X ω ^ (2 * m) ∂μ
      ≤ (θ ^ m / (Nat.factorial m : ℝ)) *
          ((Nat.factorial (2 * m) : ℝ) / s ^ (2 * m) *
            exp ((c : ℝ) * s ^ 2 / 2)) := by
        exact mul_le_mul_of_nonneg_left hmoment hcoef_nonneg
    _ = θ ^ m *
          (((Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ)) / q ^ m) *
            exp ((c : ℝ) * q / 2) := by
        rw [hs_pow, hs_sq]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
    _ ≤ θ ^ m * (((c : ℝ) + 1) ^ m) * exp (m + 1 : ℝ) := by
        have hfac := factorial_two_mul_div_factorial_le_succ_pow m
        have hratio :
            ((Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ)) / q ^ m
              ≤ ((c : ℝ) + 1) ^ m := by
          have hnum_pos : 0 < (((2 * m + 1 : ℕ) : ℝ) ^ m) := by positivity
          have hc1pow_nonneg : 0 ≤ ((c : ℝ) + 1) ^ m := by positivity
          calc
            ((Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ)) / q ^ m
                = ((Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ)) *
                  (((c : ℝ) + 1) ^ m / (((2 * m + 1 : ℕ) : ℝ) ^ m)) := by
                    dsimp [q]
                    rw [div_pow]
                    field_simp [hc1_pos.ne']
            _ ≤ (((2 * m + 1 : ℕ) : ℝ) ^ m) *
                  (((c : ℝ) + 1) ^ m / (((2 * m + 1 : ℕ) : ℝ) ^ m)) := by
                    exact mul_le_mul_of_nonneg_right hfac
                      (div_nonneg hc1pow_nonneg hnum_pos.le)
            _ = ((c : ℝ) + 1) ^ m := by
                    field_simp [ne_of_gt hnum_pos]
        have hexp_le : exp ((c : ℝ) * q / 2) ≤ exp (m + 1 : ℝ) := by
          apply exp_le_exp.mpr
          have hc_le : (c : ℝ) / ((c : ℝ) + 1) ≤ 1 := by
            rw [div_le_one hc1_pos]
            linarith
          have hnon : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) / 2 := by positivity
          calc
            (c : ℝ) * q / 2 =
                ((c : ℝ) / ((c : ℝ) + 1)) * (((2 * m + 1 : ℕ) : ℝ) / 2) := by
                  dsimp [q]
                  field_simp [hc1_pos.ne']
            _ ≤ 1 * (((2 * m + 1 : ℕ) : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right hc_le hnon
            _ ≤ (m + 1 : ℝ) := by
                norm_num
                nlinarith
        calc
          θ ^ m * (((Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ)) / q ^ m) *
              exp ((c : ℝ) * q / 2)
              ≤ θ ^ m * ((c : ℝ) + 1) ^ m * exp ((c : ℝ) * q / 2) := by
                gcongr
          _ ≤ θ ^ m * ((c : ℝ) + 1) ^ m * exp (m + 1 : ℝ) := by
                gcongr
    _ = exp 1 * (θ * ((c : ℝ) + 1) * exp 1) ^ m := by
        rw [show (m + 1 : ℝ) = (m : ℝ) + 1 by norm_num, exp_add]
        rw [show exp (m : ℝ) = exp 1 ^ m by
          rw [show (m : ℝ) = (m : ℝ) * 1 by ring, Real.exp_nat_mul]]
        rw [mul_pow, mul_pow]
        ring

/-- A geometric Taylor-term bound using any positive real proxy above the sub-Gaussian parameter. -/
private lemma integral_exp_sq_series_term_le_of_hasSubgaussianMGF_of_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ} (hθ : 0 ≤ θ)
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0) (m : ℕ) :
    ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ
      ≤ exp 1 * (θ * C0 * exp 1) ^ m := by
  let q : ℝ := ((2 * m + 1 : ℕ) : ℝ) / C0
  let s : ℝ := sqrt q
  have hq_pos : 0 < q := by
    dsimp [q]
    positivity
  have hq_nonneg : 0 ≤ q := hq_pos.le
  have hs_pos : 0 < s := by
    dsimp [s]
    exact sqrt_pos.mpr hq_pos
  have hs_pow : s ^ (2 * m) = q ^ m := by
    dsimp [s]
    rw [pow_mul, sq_sqrt hq_nonneg]
  have hs_sq : s ^ 2 = q := by
    dsimp [s]
    rw [sq_sqrt hq_nonneg]
  have hmoment := integral_even_power_le_of_hasSubgaussianMGF h hs_pos m
  have hterm_eq :
      ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ =
        (θ ^ m / (Nat.factorial m : ℝ)) * ∫ ω, X ω ^ (2 * m) ∂μ := by
    calc ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ
        = ∫ ω, (θ ^ m / (Nat.factorial m : ℝ)) * X ω ^ (2 * m) ∂μ := by
          apply integral_congr_ae
          filter_upwards with ω
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
      _ = (θ ^ m / (Nat.factorial m : ℝ)) * ∫ ω, X ω ^ (2 * m) ∂μ := by
          rw [integral_const_mul]
  rw [hterm_eq]
  have hcoef_nonneg : 0 ≤ θ ^ m / (Nat.factorial m : ℝ) := by
    positivity
  calc (θ ^ m / (Nat.factorial m : ℝ)) * ∫ ω, X ω ^ (2 * m) ∂μ
      ≤ (θ ^ m / (Nat.factorial m : ℝ)) *
          ((Nat.factorial (2 * m) : ℝ) / s ^ (2 * m) *
            exp ((c : ℝ) * s ^ 2 / 2)) := by
        exact mul_le_mul_of_nonneg_left hmoment hcoef_nonneg
    _ = θ ^ m *
          (((Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ)) / q ^ m) *
            exp ((c : ℝ) * q / 2) := by
        rw [hs_pow, hs_sq]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
    _ ≤ θ ^ m * C0 ^ m * exp (m + 1 : ℝ) := by
        have hfac := factorial_two_mul_div_factorial_le_succ_pow m
        have hratio :
            ((Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ)) / q ^ m
              ≤ C0 ^ m := by
          have hnum_pos : 0 < (((2 * m + 1 : ℕ) : ℝ) ^ m) := by positivity
          have hC0pow_nonneg : 0 ≤ C0 ^ m := by positivity
          calc
            ((Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ)) / q ^ m
                = ((Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ)) *
                  (C0 ^ m / (((2 * m + 1 : ℕ) : ℝ) ^ m)) := by
                    dsimp [q]
                    rw [div_pow]
                    field_simp [hC0.ne']
            _ ≤ (((2 * m + 1 : ℕ) : ℝ) ^ m) *
                  (C0 ^ m / (((2 * m + 1 : ℕ) : ℝ) ^ m)) := by
                    exact mul_le_mul_of_nonneg_right hfac
                      (div_nonneg hC0pow_nonneg hnum_pos.le)
            _ = C0 ^ m := by
                    field_simp [ne_of_gt hnum_pos]
        have hexp_le : exp ((c : ℝ) * q / 2) ≤ exp (m + 1 : ℝ) := by
          apply exp_le_exp.mpr
          have hc_div_le : (c : ℝ) / C0 ≤ 1 := by
            rw [div_le_one hC0]
            exact hc_le
          have hnon : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) / 2 := by positivity
          calc
            (c : ℝ) * q / 2 =
                ((c : ℝ) / C0) * (((2 * m + 1 : ℕ) : ℝ) / 2) := by
                  dsimp [q]
                  field_simp [hC0.ne']
            _ ≤ 1 * (((2 * m + 1 : ℕ) : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right hc_div_le hnon
            _ ≤ (m + 1 : ℝ) := by
                norm_num
                nlinarith
        calc
          θ ^ m * (((Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ)) / q ^ m) *
              exp ((c : ℝ) * q / 2)
              ≤ θ ^ m * C0 ^ m * exp ((c : ℝ) * q / 2) := by
                gcongr
          _ ≤ θ ^ m * C0 ^ m * exp (m + 1 : ℝ) := by
                gcongr
    _ = exp 1 * (θ * C0 * exp 1) ^ m := by
        rw [show (m + 1 : ℝ) = (m : ℝ) + 1 by norm_num, exp_add]
        rw [show exp (m : ℝ) = exp 1 ^ m by
          rw [show (m : ℝ) = (m : ℝ) * 1 by ring, Real.exp_nat_mul]]
        rw [mul_pow, mul_pow]
        ring

/-- The square-exponential Taylor integrals are summable below the explicit radius. -/
private lemma summable_integral_exp_sq_series_of_hasSubgaussianMGF {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ_small : θ * ((c : ℝ) + 1) * exp 1 < 1) :
    Summable fun m : ℕ =>
      ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ := by
  set r : ℝ := θ * ((c : ℝ) + 1) * exp 1 with hr_def
  have hr_nonneg : 0 ≤ r := by
    rw [hr_def]
    positivity
  have hgeom : Summable fun m : ℕ => exp 1 * r ^ m :=
    (summable_geometric_of_lt_one hr_nonneg (by simpa [r, hr_def] using hθ_small)).mul_left
      (exp 1)
  refine Summable.of_nonneg_of_le ?_ ?_ hgeom
  · intro m
    exact integral_nonneg_of_ae (ae_of_all _ fun ω => by
      exact div_nonneg
        (mul_nonneg (pow_nonneg hθ m) (Even.pow_nonneg (even_two.mul_right m) (X ω)))
        (Nat.cast_nonneg (Nat.factorial m)))
  · intro m
    simpa [r, hr_def] using integral_exp_sq_series_term_le_of_hasSubgaussianMGF h hθ m

/-- Summability of square-exponential Taylor integrals using a positive proxy `C0 ≥ c`. -/
private lemma summable_integral_exp_sq_series_of_hasSubgaussianMGF_of_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ} (hθ : 0 ≤ θ)
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0)
    (hθ_small : θ * C0 * exp 1 < 1) :
    Summable fun m : ℕ =>
      ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ := by
  set r : ℝ := θ * C0 * exp 1 with hr_def
  have hr_nonneg : 0 ≤ r := by
    rw [hr_def]
    positivity
  have hgeom : Summable fun m : ℕ => exp 1 * r ^ m :=
    (summable_geometric_of_lt_one hr_nonneg (by simpa [r, hr_def] using hθ_small)).mul_left
      (exp 1)
  refine Summable.of_nonneg_of_le ?_ ?_ hgeom
  · intro m
    exact integral_nonneg_of_ae (ae_of_all _ fun ω => by
      exact div_nonneg
        (mul_nonneg (pow_nonneg hθ m) (Even.pow_nonneg (even_two.mul_right m) (X ω)))
        (Nat.cast_nonneg (Nat.factorial m)))
  · intro m
    simpa [r, hr_def] using
      integral_exp_sq_series_term_le_of_hasSubgaussianMGF_of_le h hθ hC0 hc_le m

/-- Integral form of the square-exponential Taylor expansion. -/
private lemma integral_exp_mul_sq_eq_tsum_integrals {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hsum : Summable fun m : ℕ =>
      ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ) :
    ∫ ω, exp (θ * X ω ^ 2) ∂μ =
      ∑' m : ℕ, ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ := by
  let F : ℕ → Ω → ℝ :=
    fun m ω => θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ)
  have hF_nonneg : ∀ m : ℕ, 0 ≤ᵐ[μ] F m := by
    intro m
    exact ae_of_all _ fun ω => by
      dsimp [F]
      exact div_nonneg
        (mul_nonneg (pow_nonneg hθ m) (Even.pow_nonneg (even_two.mul_right m) (X ω)))
        (Nat.cast_nonneg (Nat.factorial m))
  have hF_int : ∀ m : ℕ, Integrable (F m) μ := by
    intro m
    have hpow : Integrable (fun ω => X ω ^ (2 * m)) μ := by
      exact integrable_pow_of_integrable_exp_mul
        (X := X) (t := 1) one_ne_zero
        (by simpa using h.integrable_exp_mul 1)
        (by simpa using h.integrable_exp_mul (-1))
        (2 * m)
    dsimp [F]
    exact (hpow.const_mul (θ ^ m)).div_const _
  have hF_sum_norm : Summable fun m : ℕ => ∫ ω, ‖F m ω‖ ∂μ := by
    convert hsum using 1
    ext m
    apply integral_congr_ae
    filter_upwards [hF_nonneg m] with ω hω
    rw [Real.norm_of_nonneg hω]
  have htsum := integral_tsum_of_summable_integral_norm hF_int hF_sum_norm
  change ∫ ω, exp (θ * X ω ^ 2) ∂μ = ∑' m : ℕ, ∫ ω, F m ω ∂μ
  rw [htsum]
  apply integral_congr_ae
  filter_upwards with ω
  dsimp [F]
  rw [exp_mul_sq_eq_tsum θ (X ω)]

/-- A quantitative square-exponential integral bound below the proxy radius. -/
lemma integral_exp_mul_sq_le_inv_of_hasSubgaussianMGF_of_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ} (hθ : 0 ≤ θ)
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0)
    (hθ_small : θ * C0 * exp 1 < 1) :
    ∫ ω, exp (θ * X ω ^ 2) ∂μ ≤ exp 1 * (1 - θ * C0 * exp 1)⁻¹ := by
  set r : ℝ := θ * C0 * exp 1 with hr_def
  have hr_nonneg : 0 ≤ r := by rw [hr_def]; positivity
  have hr_lt : r < 1 := by simpa [r, hr_def] using hθ_small
  have hsum :=
    summable_integral_exp_sq_series_of_hasSubgaussianMGF_of_le h hθ hC0 hc_le hθ_small
  have hgeom : Summable fun m : ℕ => exp 1 * r ^ m :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left (exp 1)
  rw [integral_exp_mul_sq_eq_tsum_integrals h hθ hsum]
  calc
    (∑' m : ℕ, ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ)
        ≤ ∑' m : ℕ, exp 1 * r ^ m := by
          refine Summable.tsum_le_tsum ?_ hsum hgeom
          intro m
          simpa [r, hr_def] using
            integral_exp_sq_series_term_le_of_hasSubgaussianMGF_of_le h hθ hC0 hc_le m
    _ = exp 1 * (1 - r)⁻¹ := by
          rw [tsum_mul_left]
          rw [tsum_geometric_of_lt_one hr_nonneg hr_lt]
    _ = exp 1 * (1 - θ * C0 * exp 1)⁻¹ := by rw [hr_def]

/-- A sharper square-exponential bound with the exact zeroth Taylor term isolated. -/
lemma integral_exp_mul_sq_le_one_add_tail_of_hasSubgaussianMGF_of_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ} (hθ : 0 ≤ θ)
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0)
    (hθ_small : θ * C0 * exp 1 < 1) :
    ∫ ω, exp (θ * X ω ^ 2) ∂μ ≤
      1 + exp 1 * ((θ * C0 * exp 1) * (1 - θ * C0 * exp 1)⁻¹) := by
  set r : ℝ := θ * C0 * exp 1 with hr_def
  let term : ℕ → ℝ :=
    fun m => ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ
  have hr_nonneg : 0 ≤ r := by rw [hr_def]; positivity
  have hr_lt : r < 1 := by simpa [r, hr_def] using hθ_small
  have hsum : Summable term := by
    simpa [term] using
      summable_integral_exp_sq_series_of_hasSubgaussianMGF_of_le h hθ hC0 hc_le hθ_small
  have hterm0 : term 0 = 1 := by
    dsimp [term]
    simp
  have htail_sum : Summable fun n : ℕ => term (n + 1) := by
    exact (summable_nat_add_iff (f := term) 1).mpr hsum
  have hgeom_tail : Summable fun n : ℕ => exp 1 * r ^ (n + 1) := by
    have hgeom_base : Summable fun n : ℕ => r ^ n :=
      summable_geometric_of_lt_one hr_nonneg hr_lt
    have hgeom_shift : Summable fun n : ℕ => r ^ (n + 1) :=
      (summable_nat_add_iff (f := fun n : ℕ => r ^ n) 1).mpr hgeom_base
    exact hgeom_shift.mul_left (exp 1)
  rw [integral_exp_mul_sq_eq_tsum_integrals h hθ (by simpa [term] using hsum)]
  change (∑' m : ℕ, term m) ≤ 1 + exp 1 * (r * (1 - r)⁻¹)
  rw [hsum.tsum_eq_zero_add, hterm0]
  gcongr
  calc
    (∑' n : ℕ, term (n + 1)) ≤ ∑' n : ℕ, exp 1 * r ^ (n + 1) := by
      refine Summable.tsum_le_tsum ?_ htail_sum hgeom_tail
      intro n
      simpa [term, r, hr_def] using
        integral_exp_sq_series_term_le_of_hasSubgaussianMGF_of_le h hθ hC0 hc_le (n + 1)
    _ = exp 1 * (r * (1 - r)⁻¹) := by
      rw [tsum_mul_left]
      rw [show (∑' n : ℕ, r ^ (n + 1)) = r * (1 - r)⁻¹ by
        have hgeom_base : Summable fun n : ℕ => r ^ n :=
          summable_geometric_of_lt_one hr_nonneg hr_lt
        have hsplit := hgeom_base.sum_add_tsum_nat_add 1
        rw [Finset.sum_range_one, tsum_geometric_of_lt_one hr_nonneg hr_lt] at hsplit
        have hshift : (∑' n : ℕ, r ^ (n + 1)) = (1 - r)⁻¹ - 1 := by
          linarith
        rw [hshift]
        have hden : 1 - r ≠ 0 := by linarith
        field_simp [hden]
        ring]

/-- A square-exponential bound with the zeroth and first Taylor terms isolated. -/
lemma integral_exp_mul_sq_le_taylor_bound
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ} (hθ : 0 ≤ θ)
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0)
    (hθ_small : θ * C0 * exp 1 < 1) :
    ∫ ω, exp (θ * X ω ^ 2) ∂μ ≤
      1 + θ * ∫ ω, X ω ^ 2 ∂μ +
        exp 1 * (((θ * C0 * exp 1) ^ 2) * (1 - θ * C0 * exp 1)⁻¹) := by
  set r : ℝ := θ * C0 * exp 1 with hr_def
  let term : ℕ → ℝ :=
    fun m => ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ
  have hr_nonneg : 0 ≤ r := by rw [hr_def]; positivity
  have hr_lt : r < 1 := by simpa [r, hr_def] using hθ_small
  have hsum : Summable term := by
    simpa [term] using
      summable_integral_exp_sq_series_of_hasSubgaussianMGF_of_le h hθ hC0 hc_le hθ_small
  have hterm0 : term 0 = 1 := by
    dsimp [term]
    simp
  have hterm1 : term 1 = θ * ∫ ω, X ω ^ 2 ∂μ := by
    dsimp [term]
    simp
    rw [integral_const_mul]
  have htail_sum : Summable fun n : ℕ => term (n + 2) := by
    exact (summable_nat_add_iff (f := term) 2).mpr hsum
  have hgeom_tail : Summable fun n : ℕ => exp 1 * r ^ (n + 2) := by
    have hgeom_base : Summable fun n : ℕ => r ^ n :=
      summable_geometric_of_lt_one hr_nonneg hr_lt
    have hgeom_shift : Summable fun n : ℕ => r ^ (n + 2) :=
      (summable_nat_add_iff (f := fun n : ℕ => r ^ n) 2).mpr hgeom_base
    exact hgeom_shift.mul_left (exp 1)
  rw [integral_exp_mul_sq_eq_tsum_integrals h hθ (by simpa [term] using hsum)]
  change (∑' m : ℕ, term m) ≤
    1 + θ * ∫ ω, X ω ^ 2 ∂μ + exp 1 * (r ^ 2 * (1 - r)⁻¹)
  have hsplit := hsum.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, hterm0, hterm1] at hsplit
  rw [← hsplit]
  gcongr
  calc
    (∑' n : ℕ, term (n + 2)) ≤ ∑' n : ℕ, exp 1 * r ^ (n + 2) := by
      refine Summable.tsum_le_tsum ?_ htail_sum hgeom_tail
      intro n
      simpa [term, r, hr_def] using
        integral_exp_sq_series_term_le_of_hasSubgaussianMGF_of_le h hθ hC0 hc_le (n + 2)
    _ = exp 1 * (r ^ 2 * (1 - r)⁻¹) := by
      rw [tsum_mul_left]
      rw [show (∑' n : ℕ, r ^ (n + 2)) = r ^ 2 * (1 - r)⁻¹ by
        have hgeom_base : Summable fun n : ℕ => r ^ n :=
          summable_geometric_of_lt_one hr_nonneg hr_lt
        have hsplit2 := hgeom_base.sum_add_tsum_nat_add 2
        rw [Finset.sum_range_succ, Finset.sum_range_one,
          tsum_geometric_of_lt_one hr_nonneg hr_lt] at hsplit2
        have hshift : (∑' n : ℕ, r ^ (n + 2)) = (1 - r)⁻¹ - (1 + r) := by
          linarith
        rw [hshift]
        have hden : 1 - r ≠ 0 := by linarith
        field_simp [hden]
        ring]

/-- A linear-in-`θ` square-exponential bound at half the explicit radius. -/
lemma integral_exp_mul_sq_le_exp_linear_of_hasSubgaussianMGF_of_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ} (hθ : 0 ≤ θ)
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0)
    (hθ_half : θ * C0 * exp 1 ≤ 1 / 2) :
    ∫ ω, exp (θ * X ω ^ 2) ∂μ ≤ exp (2 * exp 1 * (θ * C0 * exp 1)) := by
  set r : ℝ := θ * C0 * exp 1 with hr_def
  have hr_nonneg : 0 ≤ r := by rw [hr_def]; positivity
  have hr_half : r ≤ 1 / 2 := by simpa [r, hr_def] using hθ_half
  have hr_lt : r < 1 := by linarith
  have hbase :=
    integral_exp_mul_sq_le_one_add_tail_of_hasSubgaussianMGF_of_le h hθ hC0 hc_le
      (by simpa [r, hr_def] using hr_lt)
  have hden_pos : 0 < 1 - r := by linarith
  have hinv_le : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hden_pos two_pos]
    linarith
  have htail :
      exp 1 * (r * (1 - r)⁻¹) ≤ 2 * exp 1 * r := by
    have hmul : r * (1 - r)⁻¹ ≤ r * 2 :=
      mul_le_mul_of_nonneg_left hinv_le hr_nonneg
    calc
      exp 1 * (r * (1 - r)⁻¹) ≤ exp 1 * (r * 2) :=
        mul_le_mul_of_nonneg_left hmul (exp_pos 1).le
      _ = 2 * exp 1 * r := by ring
  calc
    ∫ ω, exp (θ * X ω ^ 2) ∂μ
        ≤ 1 + exp 1 * (r * (1 - r)⁻¹) := by
          simpa [r, hr_def] using hbase
    _ ≤ 1 + 2 * exp 1 * r := by linarith
    _ ≤ exp (2 * exp 1 * r) := by
          simpa [add_comm] using Real.add_one_le_exp (2 * exp 1 * r)
    _ = exp (2 * exp 1 * (θ * C0 * exp 1)) := by rw [hr_def]

/-- A second-moment bound from the square-exponential Taylor-term estimate. -/
lemma integral_sq_le_of_hasSubgaussianMGF_of_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {C0 : ℝ}
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0) :
    ∫ ω, X ω ^ 2 ∂μ ≤ exp 1 * (C0 * exp 1) := by
  have hterm :=
    integral_exp_sq_series_term_le_of_hasSubgaussianMGF_of_le h
      (θ := 1) (C0 := C0) (by norm_num) hC0 hc_le 1
  simpa using hterm

/-- A fourth-moment bound from the square-exponential Taylor-term estimate. -/
lemma integral_fourth_le_of_hasSubgaussianMGF_of_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {C0 : ℝ}
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0) :
    ∫ ω, X ω ^ 4 ∂μ ≤ 2 * exp 1 * (C0 * exp 1) ^ 2 := by
  have hterm :=
    integral_exp_sq_series_term_le_of_hasSubgaussianMGF_of_le h
      (θ := 1) (C0 := C0) (by norm_num) hC0 hc_le 2
  have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  have hterm' : ∫ ω, X ω ^ 4 / 2 ∂μ ≤ exp 1 * (C0 * exp 1) ^ 2 := by
    simpa [hfac, pow_succ] using hterm
  have hscale : ∫ ω, X ω ^ 4 / 2 ∂μ = (1 / 2 : ℝ) * ∫ ω, X ω ^ 4 ∂μ := by
    calc
      ∫ ω, X ω ^ 4 / 2 ∂μ = ∫ ω, (1 / 2 : ℝ) * X ω ^ 4 ∂μ := by
        apply integral_congr_ae
        filter_upwards with ω
        ring
      _ = (1 / 2 : ℝ) * ∫ ω, X ω ^ 4 ∂μ := by rw [integral_const_mul]
  rw [hscale] at hterm'
  nlinarith

/-- A global quadratic upper bound for the negative exponential on the nonnegative half-line. -/
private lemma exp_neg_le_one_sub_add_sq {u : ℝ} (hu : 0 ≤ u) :
    exp (-u) ≤ 1 - u + u ^ 2 := by
  have hden_pos : 0 < 1 + u := by linarith
  have hpoly_pos : 0 < 1 - u + u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have h_exp_ge : 1 + u ≤ exp u := by
    simpa [add_comm] using Real.add_one_le_exp u
  have hinv : (exp u)⁻¹ ≤ (1 + u)⁻¹ :=
    (inv_le_inv₀ (exp_pos u) hden_pos).2 h_exp_ge
  have hrat : (1 + u)⁻¹ ≤ 1 - u + u ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hden_pos]
    ring_nf
    nlinarith [pow_nonneg hu 3]
  calc
    exp (-u) = (exp u)⁻¹ := by rw [exp_neg]
    _ ≤ (1 + u)⁻¹ := hinv
    _ ≤ 1 - u + u ^ 2 := hrat

/-- The linear Taylor term cancels after multiplying by `exp (-u)`. -/
private lemma exp_neg_mul_one_add_le_one (u : ℝ) :
    exp (-u) * (1 + u) ≤ 1 := by
  have h_exp_ge : 1 + u ≤ exp u := by
    simpa [add_comm] using Real.add_one_le_exp u
  calc
    exp (-u) * (1 + u) ≤ exp (-u) * exp u := by
      exact mul_le_mul_of_nonneg_left h_exp_ge (exp_nonneg _)
    _ = 1 := by
      rw [← exp_add]
      ring_nf
      simp

/-- Positive-parameter MGF bound for a centered square of a sub-Gaussian variable. -/
private lemma integral_exp_centered_sq_le_exp_quadratic_nonneg {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ} (hθ : 0 ≤ θ)
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0)
    (hθ_half : θ * C0 * exp 1 ≤ 1 / 2) :
    ∫ ω, exp (θ * (X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ)) ∂μ ≤
      exp (2 * exp 1 * (θ * C0 * exp 1) ^ 2) := by
  set m : ℝ := ∫ ω, X ω ^ 2 ∂μ with hm_def
  set r : ℝ := θ * C0 * exp 1 with hr_def
  have hm_nonneg : 0 ≤ m := by
    rw [hm_def]
    exact integral_nonneg_of_ae (ae_of_all _ fun ω => sq_nonneg (X ω))
  have hr_nonneg : 0 ≤ r := by rw [hr_def]; positivity
  have hr_half : r ≤ 1 / 2 := by simpa [r, hr_def] using hθ_half
  have hr_lt : r < 1 := by linarith
  have hsmall : θ * C0 * exp 1 < 1 := by simpa [r, hr_def] using hr_lt
  have hbase :=
    integral_exp_mul_sq_le_taylor_bound h hθ
      hC0 hc_le hsmall
  have hcenter :
      ∫ ω, exp (θ * (X ω ^ 2 - m)) ∂μ =
        exp (-θ * m) * ∫ ω, exp (θ * X ω ^ 2) ∂μ := by
    calc
      ∫ ω, exp (θ * (X ω ^ 2 - m)) ∂μ
          = ∫ ω, exp (-θ * m) * exp (θ * X ω ^ 2) ∂μ := by
            apply integral_congr_ae
            filter_upwards with ω
            rw [← exp_add]
            congr 1
            ring
      _ = exp (-θ * m) * ∫ ω, exp (θ * X ω ^ 2) ∂μ := by
            rw [integral_const_mul]
  have htail_nonneg :
      0 ≤ exp 1 * (r ^ 2 * (1 - r)⁻¹) := by
    have hden_pos : 0 < 1 - r := by linarith
    positivity
  have hmul_base :
      exp (-θ * m) * ∫ ω, exp (θ * X ω ^ 2) ∂μ ≤
        exp (-θ * m) *
          (1 + θ * m + exp 1 * (r ^ 2 * (1 - r)⁻¹)) := by
    rw [← hm_def] at hbase
    simpa [m, r, hr_def, add_assoc] using
      mul_le_mul_of_nonneg_left hbase (exp_nonneg _)
  have hmain :
      exp (-θ * m) *
          (1 + θ * m + exp 1 * (r ^ 2 * (1 - r)⁻¹))
        ≤ 1 + exp 1 * (r ^ 2 * (1 - r)⁻¹) := by
    have hexp_le_one : exp (-θ * m) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hθ, hm_nonneg]
    have htail_mul :
        exp (-θ * m) * (exp 1 * (r ^ 2 * (1 - r)⁻¹)) ≤
          exp 1 * (r ^ 2 * (1 - r)⁻¹) := by
      calc
        exp (-θ * m) * (exp 1 * (r ^ 2 * (1 - r)⁻¹))
            ≤ 1 * (exp 1 * (r ^ 2 * (1 - r)⁻¹)) := by
              exact mul_le_mul_of_nonneg_right hexp_le_one htail_nonneg
        _ = exp 1 * (r ^ 2 * (1 - r)⁻¹) := by ring
    calc
      exp (-θ * m) *
          (1 + θ * m + exp 1 * (r ^ 2 * (1 - r)⁻¹))
          = exp (-(θ * m)) * (1 + θ * m) +
              exp (-θ * m) * (exp 1 * (r ^ 2 * (1 - r)⁻¹)) := by ring_nf
      _ ≤ 1 + exp 1 * (r ^ 2 * (1 - r)⁻¹) :=
          add_le_add (exp_neg_mul_one_add_le_one (θ * m)) htail_mul
  have htail_le :
      exp 1 * (r ^ 2 * (1 - r)⁻¹) ≤ 2 * exp 1 * r ^ 2 := by
    have hden_pos : 0 < 1 - r := by linarith
    have hinv_le : (1 - r)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hden_pos two_pos]
      linarith
    have hmul : r ^ 2 * (1 - r)⁻¹ ≤ r ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left hinv_le (sq_nonneg r)
    calc
      exp 1 * (r ^ 2 * (1 - r)⁻¹) ≤ exp 1 * (r ^ 2 * 2) :=
        mul_le_mul_of_nonneg_left hmul (exp_pos 1).le
      _ = 2 * exp 1 * r ^ 2 := by ring
  calc
    ∫ ω, exp (θ * (X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ)) ∂μ
        = ∫ ω, exp (θ * (X ω ^ 2 - m)) ∂μ := by rw [hm_def]
    _ = exp (-θ * m) * ∫ ω, exp (θ * X ω ^ 2) ∂μ := hcenter
    _ ≤ exp (-θ * m) *
          (1 + θ * m + exp 1 * (r ^ 2 * (1 - r)⁻¹)) := hmul_base
    _ ≤ 1 + exp 1 * (r ^ 2 * (1 - r)⁻¹) := hmain
    _ ≤ 1 + 2 * exp 1 * r ^ 2 := by linarith
    _ ≤ exp (2 * exp 1 * r ^ 2) := by
      simpa [add_comm] using Real.add_one_le_exp (2 * exp 1 * r ^ 2)
    _ = exp (2 * exp 1 * (θ * C0 * exp 1) ^ 2) := by rw [hr_def]

/-- Negative-parameter MGF bound for a centered square of a sub-Gaussian variable. -/
private lemma integral_exp_centered_sq_le_exp_quadratic_nonpos {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ} (hθ : θ ≤ 0)
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0) :
    ∫ ω, exp (θ * (X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ)) ∂μ ≤
      exp (2 * exp 1 * ((-θ) * C0 * exp 1) ^ 2) := by
  set a : ℝ := -θ with ha_def
  set m : ℝ := ∫ ω, X ω ^ 2 ∂μ with hm_def
  set M4 : ℝ := ∫ ω, X ω ^ 4 ∂μ with hM4_def
  have ha_nonneg : 0 ≤ a := by rw [ha_def]; linarith
  have hX2_int : Integrable (fun ω => X ω ^ 2) μ := by
    exact integrable_pow_of_integrable_exp_mul
      (X := X) (t := 1) one_ne_zero
      (by simpa using h.integrable_exp_mul 1)
      (by simpa using h.integrable_exp_mul (-1)) 2
  have hX4_int : Integrable (fun ω => X ω ^ 4) μ := by
    exact integrable_pow_of_integrable_exp_mul
      (X := X) (t := 1) one_ne_zero
      (by simpa using h.integrable_exp_mul 1)
      (by simpa using h.integrable_exp_mul (-1)) 4
  have hneg_int : Integrable (fun ω => exp (-a * X ω ^ 2)) μ := by
    exact Integrable.of_bound
      ((hX2_int.aemeasurable.const_mul (-a)).exp.aestronglyMeasurable) 1 (by
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (exp_nonneg _)]
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha_nonneg) (sq_nonneg (X ω)))
  have hpoly_int :
      Integrable (fun ω => 1 - a * X ω ^ 2 + a ^ 2 * X ω ^ 4) μ :=
    ((integrable_const 1).sub (hX2_int.const_mul a)).add (hX4_int.const_mul (a ^ 2))
  have hneg_bound :
      ∫ ω, exp (-a * X ω ^ 2) ∂μ ≤ 1 - a * m + a ^ 2 * M4 := by
    have hpoint :
        (fun ω => exp (-a * X ω ^ 2)) ≤ᵐ[μ]
          fun ω => 1 - a * X ω ^ 2 + a ^ 2 * X ω ^ 4 := by
      filter_upwards with ω
      have hbasic := exp_neg_le_one_sub_add_sq
        (mul_nonneg ha_nonneg (sq_nonneg (X ω)))
      calc
        exp (-a * X ω ^ 2) = exp (-(a * X ω ^ 2)) := by ring_nf
        _ ≤ 1 - (a * X ω ^ 2) + (a * X ω ^ 2) ^ 2 := hbasic
        _ = 1 - a * X ω ^ 2 + a ^ 2 * X ω ^ 4 := by ring_nf
    calc
      ∫ ω, exp (-a * X ω ^ 2) ∂μ
          ≤ ∫ ω, 1 - a * X ω ^ 2 + a ^ 2 * X ω ^ 4 ∂μ :=
            integral_mono_ae hneg_int hpoly_int hpoint
      _ = 1 - a * m + a ^ 2 * M4 := by
        calc
          ∫ ω, 1 - a * X ω ^ 2 + a ^ 2 * X ω ^ 4 ∂μ
              = ∫ ω, (1 - a * X ω ^ 2) + a ^ 2 * X ω ^ 4 ∂μ := by rfl
          _ = ∫ ω, 1 - a * X ω ^ 2 ∂μ + ∫ ω, a ^ 2 * X ω ^ 4 ∂μ := by
              rw [show (fun ω => (1 - a * X ω ^ 2) + a ^ 2 * X ω ^ 4) =
                (fun ω => 1 - a * X ω ^ 2) + (fun ω => a ^ 2 * X ω ^ 4) by
                rfl]
              exact integral_add ((integrable_const 1).sub (hX2_int.const_mul a))
                (hX4_int.const_mul (a ^ 2))
          _ = (1 - a * m) + a ^ 2 * M4 := by
              rw [integral_sub (integrable_const 1) (hX2_int.const_mul a)]
              rw [integral_const_mul, integral_const_mul]
              simp [hm_def, hM4_def]
          _ = 1 - a * m + a ^ 2 * M4 := by ring_nf
  have hcenter :
      ∫ ω, exp (θ * (X ω ^ 2 - m)) ∂μ =
        exp (a * m) * ∫ ω, exp (-a * X ω ^ 2) ∂μ := by
    calc
      ∫ ω, exp (θ * (X ω ^ 2 - m)) ∂μ
          = ∫ ω, exp (a * m) * exp (-a * X ω ^ 2) ∂μ := by
            apply integral_congr_ae
            filter_upwards with ω
            rw [← exp_add]
            congr 1
            rw [ha_def]
            ring_nf
      _ = exp (a * m) * ∫ ω, exp (-a * X ω ^ 2) ∂μ := by
            rw [integral_const_mul]
  have hM4_bound : M4 ≤ 2 * exp 1 * (C0 * exp 1) ^ 2 := by
    rw [hM4_def]
    exact integral_fourth_le_of_hasSubgaussianMGF_of_le h hC0 hc_le
  have hmgf_le_exp_M4 :
      exp (a * m) * ∫ ω, exp (-a * X ω ^ 2) ∂μ ≤ exp (a ^ 2 * M4) := by
    calc
      exp (a * m) * ∫ ω, exp (-a * X ω ^ 2) ∂μ
          ≤ exp (a * m) * (1 - a * m + a ^ 2 * M4) := by
            exact mul_le_mul_of_nonneg_left hneg_bound (exp_nonneg _)
      _ ≤ exp (a * m) * exp (-a * m + a ^ 2 * M4) := by
            exact mul_le_mul_of_nonneg_left
              (by linarith [Real.add_one_le_exp (-a * m + a ^ 2 * M4)])
              (exp_nonneg _)
      _ = exp (a ^ 2 * M4) := by
            rw [← exp_add]
            ring_nf
  have hquad_le :
      a ^ 2 * M4 ≤ a ^ 2 * (2 * exp 1 * (C0 * exp 1) ^ 2) :=
    mul_le_mul_of_nonneg_left hM4_bound (sq_nonneg a)
  calc
    ∫ ω, exp (θ * (X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ)) ∂μ
        = ∫ ω, exp (θ * (X ω ^ 2 - m)) ∂μ := by rw [hm_def]
    _ = exp (a * m) * ∫ ω, exp (-a * X ω ^ 2) ∂μ := hcenter
    _ ≤ exp (a ^ 2 * M4) := hmgf_le_exp_M4
    _ ≤ exp (a ^ 2 * (2 * exp 1 * (C0 * exp 1) ^ 2)) :=
        exp_le_exp.mpr hquad_le
    _ = exp (2 * exp 1 * ((-θ) * C0 * exp 1) ^ 2) := by
        rw [ha_def]
        ring_nf

/-- Square-exponential integrability from summability of the nonnegative moment series. -/
private lemma integrable_exp_mul_sq_of_summable_integrals {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hsum : Summable fun m : ℕ =>
      ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ) :
    Integrable (fun ω => exp (θ * X ω ^ 2)) μ := by
  let F : ℕ → Ω → ℝ :=
    fun m ω => θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ)
  have hF_nonneg : ∀ m : ℕ, 0 ≤ᵐ[μ] F m := by
    intro m
    exact ae_of_all _ fun ω => by
      dsimp [F]
      exact div_nonneg
        (mul_nonneg (pow_nonneg hθ m) (Even.pow_nonneg (even_two.mul_right m) (X ω)))
        (Nat.cast_nonneg (Nat.factorial m))
  have hF_int : ∀ m : ℕ, Integrable (F m) μ := by
    intro m
    have hpow : Integrable (fun ω => X ω ^ (2 * m)) μ := by
      exact integrable_pow_of_integrable_exp_mul
        (X := X) (t := 1) one_ne_zero
        (by simpa using h.integrable_exp_mul 1)
        (by simpa using h.integrable_exp_mul (-1))
        (2 * m)
    dsimp [F]
    exact (hpow.const_mul (θ ^ m)).div_const _
  have hF_integral_nonneg : ∀ m : ℕ, 0 ≤ ∫ ω, F m ω ∂μ := by
    intro m
    exact integral_nonneg_of_ae (hF_nonneg m)
  have hF_lintegral_eq :
      (∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal (F m ω) ∂μ) =
        ENNReal.ofReal (∑' m : ℕ, ∫ ω, F m ω ∂μ) := by
    calc (∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal (F m ω) ∂μ)
        = ∑' m : ℕ, ENNReal.ofReal (∫ ω, F m ω ∂μ) := by
          congr with m
          exact (ofReal_integral_eq_lintegral_ofReal (hF_int m) (hF_nonneg m)).symm
      _ = ENNReal.ofReal (∑' m : ℕ, ∫ ω, F m ω ∂μ) := by
          exact (ENNReal.ofReal_tsum_of_nonneg hF_integral_nonneg hsum).symm
  have h_exp_lintegral_eq :
      ∫⁻ ω, ENNReal.ofReal (exp (θ * X ω ^ 2)) ∂μ =
        ∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal (F m ω) ∂μ := by
    calc ∫⁻ ω, ENNReal.ofReal (exp (θ * X ω ^ 2)) ∂μ
        = ∫⁻ ω, ∑' m : ℕ, ENNReal.ofReal (F m ω) ∂μ := by
          apply lintegral_congr_ae
          filter_upwards with ω
          have hsummable :
              Summable fun m : ℕ => F m ω := by
            convert Real.summable_pow_div_factorial (θ * X ω ^ 2) using 1
            ext m
            dsimp [F]
            rw [mul_pow, ← pow_mul]
          rw [exp_mul_sq_eq_tsum θ (X ω)]
          exact ENNReal.ofReal_tsum_of_nonneg
            (fun m => by
              show 0 ≤ θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ)
              exact div_nonneg
                (mul_nonneg (pow_nonneg hθ m)
                  (Even.pow_nonneg (even_two.mul_right m) (X ω)))
                (Nat.cast_nonneg (Nat.factorial m))) hsummable
      _ = ∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal (F m ω) ∂μ := by
          rw [lintegral_tsum]
          intro m
          exact (hF_int m).aemeasurable.ennreal_ofReal
  have h_exp_lintegral_ne_top :
      ∫⁻ ω, ENNReal.ofReal (exp (θ * X ω ^ 2)) ∂μ ≠ ⊤ := by
    rw [h_exp_lintegral_eq, hF_lintegral_eq]
    exact ENNReal.ofReal_ne_top
  exact (lintegral_ofReal_ne_top_iff_integrable
    ((h.aemeasurable.pow_const 2).const_mul θ).exp.aestronglyMeasurable
    (ae_of_all _ fun ω => (exp_pos _).le)).mp h_exp_lintegral_ne_top

/-- Square-exponential integrability for a sub-Gaussian variable at small positive parameter. -/
lemma integrable_exp_mul_sq_of_hasSubgaussianMGF {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ_small : θ * ((c : ℝ) + 1) * exp 1 < 1) :
    Integrable (fun ω => exp (θ * X ω ^ 2)) μ :=
  integrable_exp_mul_sq_of_summable_integrals h hθ
    (summable_integral_exp_sq_series_of_hasSubgaussianMGF h hθ hθ_small)

/-- Small-parameter square-exponential integrability using a positive proxy `C0 ≥ c`. -/
lemma integrable_exp_mul_sq_of_hasSubgaussianMGF_of_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ} (hθ : 0 ≤ θ)
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0)
    (hθ_small : θ * C0 * exp 1 < 1) :
    Integrable (fun ω => exp (θ * X ω ^ 2)) μ :=
  integrable_exp_mul_sq_of_summable_integrals h hθ
    (summable_integral_exp_sq_series_of_hasSubgaussianMGF_of_le h hθ hC0 hc_le hθ_small)

/-- Local exponential integrability for centered squares of sub-Gaussian variables. -/
lemma integrable_exp_centered_sq_of_hasSubgaussianMGF_of_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ}
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0)
    (hθ_abs : |θ| * C0 * exp 1 < 1) :
    Integrable (fun ω => exp (θ * (X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ))) μ := by
  set m : ℝ := ∫ ω, X ω ^ 2 ∂μ with hm_def
  rcases le_total 0 θ with hθ_nonneg | hθ_nonpos
  · have hsmall : θ * C0 * exp 1 < 1 := by
      simpa [abs_of_nonneg hθ_nonneg] using hθ_abs
    have hsq_int :=
      integrable_exp_mul_sq_of_hasSubgaussianMGF_of_le h hθ_nonneg hC0 hc_le hsmall
    convert hsq_int.const_mul (exp (-θ * m)) using 1
    ext ω
    rw [← exp_add]
    rw [hm_def]
    ring_nf
  · set a : ℝ := -θ with ha_def
    have ha_nonneg : 0 ≤ a := by rw [ha_def]; linarith
    have hX2_int : Integrable (fun ω => X ω ^ 2) μ := by
      exact integrable_pow_of_integrable_exp_mul
        (X := X) (t := 1) one_ne_zero
        (by simpa using h.integrable_exp_mul 1)
        (by simpa using h.integrable_exp_mul (-1)) 2
    have hneg_int : Integrable (fun ω => exp (-a * X ω ^ 2)) μ := by
      exact Integrable.of_bound
        ((hX2_int.aemeasurable.const_mul (-a)).exp.aestronglyMeasurable) 1 (by
          filter_upwards with ω
          rw [Real.norm_eq_abs, abs_of_nonneg (exp_nonneg _)]
          rw [Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha_nonneg) (sq_nonneg (X ω)))
    convert hneg_int.const_mul (exp (a * m)) using 1
    ext ω
    rw [← exp_add]
    rw [hm_def, ha_def]
    ring_nf

private lemma integrable_exp_mul_snd_fst_prod_of_hasSubgaussianMGF_of_le
    {νX νY : Measure ℝ} [IsProbabilityMeasure νX] [IsProbabilityMeasure νY]
    {cX cY : ℝ≥0} (hX : HasSubgaussianMGF id cX νX)
    (hY : HasSubgaussianMGF id cY νY) {C0 θ : ℝ}
    (hC0 : 0 < C0) (hcX : (cX : ℝ) ≤ C0) (hcY : (cY : ℝ) ≤ C0)
    (hθ_half : (C0 * θ ^ 2 / 2) * C0 * exp 1 ≤ 1 / 2) :
    Integrable (fun p : ℝ × ℝ => exp (θ * p.2 * p.1)) (νY.prod νX) := by
  let f : ℝ × ℝ → ℝ := fun p => exp (θ * p.2 * p.1)
  have hf_aesm : AEStronglyMeasurable f (νY.prod νX) := by
    dsimp [f]
    fun_prop
  rw [integrable_prod_iff hf_aesm]
  constructor
  · filter_upwards with y
    have hinner := hX.integrable_exp_mul (θ * y)
    convert hinner using 1
    ext x
    dsimp [f]
    ring_nf
  · have hθ2_nonneg : 0 ≤ C0 * θ ^ 2 / 2 := by positivity
    have hbound_int :
        Integrable (fun y : ℝ => exp ((C0 * θ ^ 2 / 2) * y ^ 2)) νY :=
      integrable_exp_mul_sq_of_hasSubgaussianMGF_of_le hY hθ2_nonneg hC0 hcY (by
        linarith [hθ_half])
    refine Integrable.mono' hbound_int ?_ ?_
    · exact hf_aesm.norm.integral_prod_right'
    · filter_upwards with y
      have hinner_eq :
          ∫ x, ‖f (y, x)‖ ∂νX = mgf id νX (θ * y) := by
        unfold mgf
        apply integral_congr_ae
        filter_upwards with x
        dsimp [f]
        rw [abs_of_nonneg (exp_nonneg _)]
        ring_nf
      have hmgf := hX.mgf_le (θ * y)
      have hquad_le :
          (cX : ℝ) * (θ * y) ^ 2 / 2 ≤ C0 * θ ^ 2 * y ^ 2 / 2 := by
        have hnonneg : 0 ≤ (θ * y) ^ 2 / 2 := by positivity
        calc
          (cX : ℝ) * (θ * y) ^ 2 / 2 =
              (cX : ℝ) * ((θ * y) ^ 2 / 2) := by ring_nf
          _ ≤ C0 * ((θ * y) ^ 2 / 2) := mul_le_mul_of_nonneg_right hcX hnonneg
          _ = C0 * θ ^ 2 * y ^ 2 / 2 := by ring_nf
      have hle :
          ∫ x, ‖f (y, x)‖ ∂νX ≤ exp ((C0 * θ ^ 2 / 2) * y ^ 2) := by
        rw [hinner_eq]
        calc
          mgf id νX (θ * y) ≤ exp ((cX : ℝ) * (θ * y) ^ 2 / 2) := hmgf
          _ ≤ exp (C0 * θ ^ 2 * y ^ 2 / 2) := exp_le_exp.mpr hquad_le
          _ = exp ((C0 * θ ^ 2 / 2) * y ^ 2) := by ring_nf
      rw [Real.norm_eq_abs, abs_of_nonneg ?_]
      · exact hle
      · exact integral_nonneg fun x => norm_nonneg _

private lemma integral_exp_mul_snd_fst_prod_le_of_hasSubgaussianMGF_of_le
    {νX νY : Measure ℝ} [IsProbabilityMeasure νX] [IsProbabilityMeasure νY]
    {cX cY : ℝ≥0} (hX : HasSubgaussianMGF id cX νX)
    (hY : HasSubgaussianMGF id cY νY) {C0 θ : ℝ}
    (hC0 : 0 < C0) (hcX : (cX : ℝ) ≤ C0) (hcY : (cY : ℝ) ≤ C0)
    (hθ_half : (C0 * θ ^ 2 / 2) * C0 * exp 1 ≤ 1 / 2) :
    ∫ p : ℝ × ℝ, exp (θ * p.2 * p.1) ∂(νY.prod νX) ≤
      exp (exp 1 ^ 2 * C0 ^ 2 * θ ^ 2) := by
  let f : ℝ × ℝ → ℝ := fun p => exp (θ * p.2 * p.1)
  have hf_int :
      Integrable f (νY.prod νX) :=
    integrable_exp_mul_snd_fst_prod_of_hasSubgaussianMGF_of_le
      hX hY hC0 hcX hcY hθ_half
  have hθ2_nonneg : 0 ≤ C0 * θ ^ 2 / 2 := by positivity
  have hbound_int :
      Integrable (fun y : ℝ => exp ((C0 * θ ^ 2 / 2) * y ^ 2)) νY :=
    integrable_exp_mul_sq_of_hasSubgaussianMGF_of_le hY hθ2_nonneg hC0 hcY (by
      linarith [hθ_half])
  have houter_bound :
      (fun y : ℝ => ∫ x, f (y, x) ∂νX) ≤ᵐ[νY]
        fun y : ℝ => exp ((C0 * θ ^ 2 / 2) * y ^ 2) := by
    filter_upwards with y
    have hinner_eq :
        ∫ x, f (y, x) ∂νX = mgf id νX (θ * y) := by
      unfold mgf
      apply integral_congr_ae
      filter_upwards with x
      dsimp [f]
      ring_nf
    have hmgf := hX.mgf_le (θ * y)
    have hquad_le :
        (cX : ℝ) * (θ * y) ^ 2 / 2 ≤ C0 * θ ^ 2 * y ^ 2 / 2 := by
      have hnonneg : 0 ≤ (θ * y) ^ 2 / 2 := by positivity
      calc
        (cX : ℝ) * (θ * y) ^ 2 / 2 =
            (cX : ℝ) * ((θ * y) ^ 2 / 2) := by ring_nf
        _ ≤ C0 * ((θ * y) ^ 2 / 2) := mul_le_mul_of_nonneg_right hcX hnonneg
        _ = C0 * θ ^ 2 * y ^ 2 / 2 := by ring_nf
    rw [hinner_eq]
    calc
      mgf id νX (θ * y) ≤ exp ((cX : ℝ) * (θ * y) ^ 2 / 2) := hmgf
      _ ≤ exp (C0 * θ ^ 2 * y ^ 2 / 2) := exp_le_exp.mpr hquad_le
      _ = exp ((C0 * θ ^ 2 / 2) * y ^ 2) := by ring_nf
  calc
    ∫ p : ℝ × ℝ, exp (θ * p.2 * p.1) ∂(νY.prod νX)
        = ∫ y, ∫ x, f (y, x) ∂νX ∂νY := by
          rw [integral_prod f hf_int]
    _ ≤ ∫ y, exp ((C0 * θ ^ 2 / 2) * y ^ 2) ∂νY := by
          exact integral_mono_ae hf_int.integral_prod_left hbound_int houter_bound
    _ ≤ exp (2 * exp 1 * ((C0 * θ ^ 2 / 2) * C0 * exp 1)) :=
          integral_exp_mul_sq_le_exp_linear_of_hasSubgaussianMGF_of_le
            hY hθ2_nonneg hC0 hcY hθ_half
    _ = exp (exp 1 ^ 2 * C0 ^ 2 * θ ^ 2) := by
          congr 1
          ring_nf

/-- The product of independent sub-Gaussian variables with proxies bounded by `C0` has
an integrable exponential tilt when `(C0 * θ ^ 2 / 2) * C0 * exp 1 ≤ 1 / 2`. -/
lemma integrable_exp_mul_prod_of_indepFun_hasSubgaussianMGF_of_le
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (h_indep : X ⟂ᵢ[μ] Y)
    {cX cY : ℝ≥0} (hX : HasSubgaussianMGF X cX μ)
    (hY : HasSubgaussianMGF Y cY μ) {C0 θ : ℝ}
    (hC0 : 0 < C0) (hcX : (cX : ℝ) ≤ C0) (hcY : (cY : ℝ) ≤ C0)
    (hθ_half : (C0 * θ ^ 2 / 2) * C0 * exp 1 ≤ 1 / 2) :
    Integrable (fun ω => exp (θ * X ω * Y ω)) μ := by
  let φ : Ω → ℝ × ℝ := fun ω => (Y ω, X ω)
  let g : ℝ × ℝ → ℝ := fun p => exp (θ * p.2 * p.1)
  have hφ : AEMeasurable φ μ :=
    (hY.aestronglyMeasurable.prodMk hX.aestronglyMeasurable).aemeasurable
  have hg : AEStronglyMeasurable g (μ.map φ) := by
    dsimp [g]
    fun_prop
  have hprod_int :
      Integrable g ((μ.map Y).prod (μ.map X)) :=
    @integrable_exp_mul_snd_fst_prod_of_hasSubgaussianMGF_of_le (μ.map X) (μ.map Y)
      (Measure.isProbabilityMeasure_map hX.aemeasurable)
      (Measure.isProbabilityMeasure_map hY.aemeasurable) cX cY
      ((HasSubgaussianMGF.id_map_iff hX.aemeasurable).2 hX)
      ((HasSubgaussianMGF.id_map_iff hY.aemeasurable).2 hY)
      C0 θ hC0 hcX hcY hθ_half
  have hmap_eq :
      μ.map φ = (μ.map Y).prod (μ.map X) := by
    simpa [φ] using (h_indep.symm.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable)
  have hmap_int : Integrable g (μ.map φ) := by
    rwa [hmap_eq]
  have hcomp := (integrable_map_measure hg hφ).1 hmap_int
  convert hcomp using 1
  ext ω
  dsimp [g, φ]

/-- For independent sub-Gaussian variables with proxies bounded by `C0`, the MGF of their
product is at most `exp (exp 1 ^ 2 * C0 ^ 2 * θ ^ 2)` throughout the stated tilt radius. -/
lemma integral_exp_mul_prod_le_of_indepFun_hasSubgaussianMGF_of_le
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (h_indep : X ⟂ᵢ[μ] Y)
    {cX cY : ℝ≥0} (hX : HasSubgaussianMGF X cX μ)
    (hY : HasSubgaussianMGF Y cY μ) {C0 θ : ℝ}
    (hC0 : 0 < C0) (hcX : (cX : ℝ) ≤ C0) (hcY : (cY : ℝ) ≤ C0)
    (hθ_half : (C0 * θ ^ 2 / 2) * C0 * exp 1 ≤ 1 / 2) :
    ∫ ω, exp (θ * X ω * Y ω) ∂μ ≤ exp (exp 1 ^ 2 * C0 ^ 2 * θ ^ 2) := by
  let φ : Ω → ℝ × ℝ := fun ω => (Y ω, X ω)
  let g : ℝ × ℝ → ℝ := fun p => exp (θ * p.2 * p.1)
  have hφ : AEMeasurable φ μ :=
    (hY.aestronglyMeasurable.prodMk hX.aestronglyMeasurable).aemeasurable
  have hg : AEStronglyMeasurable g (μ.map φ) := by
    dsimp [g]
    fun_prop
  have hmap_eq :
      μ.map φ = (μ.map Y).prod (μ.map X) := by
    simpa [φ] using (h_indep.symm.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable)
  have hprod_bound :
      ∫ p : ℝ × ℝ, g p ∂((μ.map Y).prod (μ.map X)) ≤
        exp (exp 1 ^ 2 * C0 ^ 2 * θ ^ 2) :=
    @integral_exp_mul_snd_fst_prod_le_of_hasSubgaussianMGF_of_le (μ.map X) (μ.map Y)
      (Measure.isProbabilityMeasure_map hX.aemeasurable)
      (Measure.isProbabilityMeasure_map hY.aemeasurable) cX cY
      ((HasSubgaussianMGF.id_map_iff hX.aemeasurable).2 hX)
      ((HasSubgaussianMGF.id_map_iff hY.aemeasurable).2 hY)
      C0 θ hC0 hcX hcY hθ_half
  calc
    ∫ ω, exp (θ * X ω * Y ω) ∂μ
        = ∫ p : ℝ × ℝ, g p ∂(μ.map φ) := by
          rw [integral_map hφ hg]
    _ = ∫ p : ℝ × ℝ, g p ∂((μ.map Y).prod (μ.map X)) := by rw [hmap_eq]
    _ ≤ exp (exp 1 ^ 2 * C0 ^ 2 * θ ^ 2) := hprod_bound

/-- CGF bound for a centered square of a sub-Gaussian variable. -/
lemma centered_sq_cgf_le_of_hasSubgaussianMGF_of_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ}
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0)
    (hθ_abs : |θ| * C0 * exp 1 ≤ 1 / 2) :
    cgf (fun ω => X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ) μ θ ≤
      2 * exp 1 * (θ * C0 * exp 1) ^ 2 := by
  have hθ_abs_lt : |θ| * C0 * exp 1 < 1 := by
    linarith
  have hint := integrable_exp_centered_sq_of_hasSubgaussianMGF_of_le h hC0 hc_le hθ_abs_lt
  have hmgf_pos :
      0 < mgf (fun ω => X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ) μ θ :=
    mgf_pos hint
  have hmgf_le :
      mgf (fun ω => X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ) μ θ ≤
        exp (2 * exp 1 * (θ * C0 * exp 1) ^ 2) := by
    rcases le_total 0 θ with hθ_nonneg | hθ_nonpos
    · have hhalf : θ * C0 * exp 1 ≤ 1 / 2 := by
        simpa [abs_of_nonneg hθ_nonneg] using hθ_abs
      simpa [mgf] using
        integral_exp_centered_sq_le_exp_quadratic_nonneg h hθ_nonneg hC0 hc_le hhalf
    · have hbound :=
        integral_exp_centered_sq_le_exp_quadratic_nonpos h hθ_nonpos hC0 hc_le
      calc
        mgf (fun ω => X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ) μ θ
            ≤ exp (2 * exp 1 * ((-θ) * C0 * exp 1) ^ 2) := by
              simpa [mgf] using hbound
        _ = exp (2 * exp 1 * (θ * C0 * exp 1) ^ 2) := by ring_nf
  calc
    cgf (fun ω => X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ) μ θ
        = log (mgf (fun ω => X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ) μ θ) := rfl
    _ ≤ log (exp (2 * exp 1 * (θ * C0 * exp 1) ^ 2)) :=
        log_le_log hmgf_pos hmgf_le
    _ = 2 * exp 1 * (θ * C0 * exp 1) ^ 2 := by rw [log_exp]

end ProbabilityTheory
