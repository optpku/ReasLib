/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Notation

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moments of the beta distribution

The beta measure is concentrated on the unit interval. For positive shape
parameters `r` and `s`, every absolute natural power is integrable, and the
`n`th raw moment is the beta function ratio `beta (r + n) s / beta r s`.
Equivalently it is the product of `(r + k) / (r + s + k)` over `k < n`.
The product formula also holds for the expectation of the corresponding power of
any random variable with this law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 5.
-/

public section

open MeasureTheory
open scoped BigOperators ProbabilityTheory

namespace ProbabilityTheory

/-- For any real shapes `a` and `b`, the measure `betaMeasure a b` is concentrated on `[0, 1]`. -/
theorem ae_mem_Icc_betaMeasure (a b : ℝ) :
    ∀ᵐ x ∂betaMeasure a b, x ∈ Set.Icc (0 : ℝ) 1 := by
  have hDensity : Measurable (betaPDF a b) :=
    ENNReal.measurable_ofReal.comp (measurable_betaPDFReal a b)
  rw [betaMeasure, ae_withDensity_iff hDensity]
  filter_upwards with x hx
  -- The Beta density vanishes outside the unit interval.
  constructor
  · by_contra hx_neg
    exact hx (betaPDF_eq_zero_of_nonpos (le_of_not_ge hx_neg))
  · by_contra hx_gt
    exact hx (betaPDF_eq_zero_of_one_le (le_of_lt (not_le.mp hx_gt)))

/-- For positive Beta shapes `a` and `b`, every absolute natural power is integrable
under `betaMeasure a b`. -/
theorem integrable_abs_pow_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ n) (betaMeasure a b) := by
  have hMass : betaMeasure a b Set.univ < ⊤ := by
    rw [(isProbabilityMeasureBeta ha hb).measure_univ]
    exact ENNReal.one_lt_top
  apply integrableOn_univ.mp
  refine IntegrableOn.of_bound hMass ((continuous_id.abs.pow n).aestronglyMeasurable) 1 ?_
  rw [Measure.restrict_univ]
  filter_upwards [ae_mem_Icc_betaMeasure a b] with x hx
  have hAbs : |x| ≤ 1 := by
    simpa [abs_of_nonneg hx.1] using hx.2
  have hPow : |x| ^ n ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg x) hAbs n
  simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) n)] using hPow

/-- For positive shape parameters, the real-valued Beta density integrates to `1`. -/
lemma integral_betaPDF_toReal_eq_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x, (betaPDF a b x).toReal = 1 := by
  -- Convert the `ENNReal` normalization of `betaPDF` into an ordinary real integral.
  rw [MeasureTheory.integral_toReal]
  · simp [lintegral_betaPDF_eq_one ha hb]
  · change AEMeasurable (ENNReal.ofReal ∘ betaPDFReal a b) volume
    exact (ENNReal.measurable_ofReal.comp (measurable_betaPDFReal a b)).aemeasurable
  · exact Filter.Eventually.of_forall fun x ↦ by simp [betaPDF]

/-- Multiplying the Beta density with positive shapes `r` and `s` by `x ^ n` gives the
density with first shape `r + n` scaled by `beta (r + n) s / beta r s`. -/
private lemma betaPDF_toReal_mul_pow
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (n : ℕ) (x : ℝ) :
    (betaPDF r s x).toReal * x ^ n =
      (beta (r + n) s / beta r s) * (betaPDF (r + n) s x).toReal := by
  rcases le_or_gt x 0 with hx_nonpos | hx_pos
  · -- Outside `(0, 1)` on the left, both Beta densities vanish.
    rw [betaPDF_eq_zero_of_nonpos hx_nonpos, betaPDF_eq_zero_of_nonpos hx_nonpos]
    simp
  · rcases le_or_gt 1 x with hx_one | hx_lt
    · -- Outside `(0, 1)` on the right, both Beta densities vanish.
      rw [betaPDF_eq_zero_of_one_le hx_one, betaPDF_eq_zero_of_one_le hx_one]
      simp
    · have hrn : 0 < r + n := by positivity
      have hmem : 0 < x ∧ x < 1 := ⟨hx_pos, hx_lt⟩
      have h_density :
          0 ≤ (1 / beta r s) * x ^ (r - 1) * (1 - x) ^ (s - 1) :=
        by
          have hpos := (betaPDFReal_pos hx_pos hx_lt hr hs).le
          rw [betaPDFReal, ite_eq_left hmem] at hpos
          exact hpos
      have h_shifted :
          0 ≤ (1 / beta (r + n) s) * x ^ (r + n - 1) * (1 - x) ^ (s - 1) :=
        by
          have hpos := (betaPDFReal_pos hx_pos hx_lt hrn hs).le
          rw [betaPDFReal, ite_eq_left hmem] at hpos
          exact hpos
      have hconst :
          (1 / beta r s) =
            (beta (r + n) s / beta r s) * (1 / beta (r + n) s) := by
        field_simp [ne_of_gt (beta_pos hr hs), ne_of_gt (beta_pos hrn hs)]
      have hpow : x ^ (r - 1) * x ^ (n : ℝ) = x ^ (r + n - 1) := by
        rw [← Real.rpow_add hx_pos]
        congr 1
        ring
      -- On `(0, 1)`, both densities are given by the explicit formula.
      rw [betaPDF_of_pos_lt_one hx_pos hx_lt, betaPDF_of_pos_lt_one hx_pos hx_lt]
      rw [ENNReal.toReal_ofReal h_density, ENNReal.toReal_ofReal h_shifted]
      rw [← Real.rpow_natCast x n]
      calc
        ((1 / beta r s) * x ^ (r - 1) * (1 - x) ^ (s - 1)) * x ^ (n : ℝ)
            = (1 / beta r s) * (x ^ (r - 1) * x ^ (n : ℝ)) * (1 - x) ^ (s - 1) := by
                ac_rfl
        _ = (1 / beta r s) * x ^ (r + n - 1) * (1 - x) ^ (s - 1) := by rw [hpow]
        _ = ((beta (r + n) s / beta r s) * (1 / beta (r + n) s)) *
              x ^ (r + n - 1) * (1 - x) ^ (s - 1) := by rw [hconst]
        _ = (beta (r + n) s / beta r s) *
              ((1 / beta (r + n) s) * x ^ (r + n - 1) * (1 - x) ^ (s - 1)) := by
                ac_rfl

/-- For positive `a` and `s`, increasing the first Beta parameter by one multiplies
`beta a s` by `a / (a + s)`. -/
private lemma beta_add_one_eq_mul_beta (a s : ℝ) (ha : 0 < a) (hs : 0 < s) :
    beta (a + 1) s = (a / (a + s)) * beta a s := by
  have has : a + s ≠ 0 := (add_pos ha hs).ne'
  -- Rewrite both Beta functions in terms of Gamma functions and apply the Gamma recurrence.
  rw [beta, beta, Real.Gamma_add_one ha.ne']
  rw [show a + 1 + s = (a + s) + 1 by ring]
  rw [Real.Gamma_add_one has]
  field_simp [ne_of_gt (Real.Gamma_pos_of_pos ha), ne_of_gt (Real.Gamma_pos_of_pos hs),
    ne_of_gt (Real.Gamma_pos_of_pos (add_pos ha hs))]

/-- For positive shapes `r` and `s`, the `n`th raw moment of `betaMeasure r s` is
`beta (r + n) s / beta r s`. -/
lemma integral_pow_betaMeasure_eq_beta_ratio
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (n : ℕ) :
    ∫ x, x ^ n ∂betaMeasure r s = beta (r + n) s / beta r s := by
  have h_meas :
      Measurable (betaPDF r s) := by
    change Measurable (ENNReal.ofReal ∘ betaPDFReal r s)
    exact ENNReal.measurable_ofReal.comp (measurable_betaPDFReal r s)
  -- Rewrite the expectation against `betaMeasure` as an ordinary integral against Lebesgue measure.
  calc
    ∫ x, x ^ n ∂betaMeasure r s = ∫ x, (betaPDF r s x).toReal * x ^ n := by
      rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul h_meas]
      · simp only [smul_eq_mul]
      · exact Filter.Eventually.of_forall fun x : ℝ ↦ by simp [betaPDF]
    _ = ∫ x, (beta (r + n) s / beta r s) * (betaPDF (r + n) s x).toReal := by
      refine integral_congr_ae <| Filter.Eventually.of_forall fun x ↦
        betaPDF_toReal_mul_pow r s hr hs n x
    _ = beta (r + n) s / beta r s := by
      rw [integral_const_mul, integral_betaPDF_toReal_eq_one (r + n) s (by positivity) hs, mul_one]

/-- With positive shapes `r` and `s`, the ratio `beta (r + n) s / beta r s` is the
product of `(r + k) / (r + s + k)` over `k < n`. -/
private lemma beta_ratio_eq_prod (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (n : ℕ) :
    beta (r + n) s / beta r s = ∏ k ∈ Finset.range n, (r + k) / (r + s + k) := by
  induction n with
  | zero =>
      -- The empty product matches the trivial Beta ratio.
      simp [ne_of_gt (beta_pos hr hs)]
  | succ n ih =>
      have hrn : 0 < r + n := by positivity
      have hsucc :
          beta (r + n + 1) s / beta r s
            = ∏ k ∈ Finset.range (n + 1), (r + k) / (r + s + k) := by
        calc
          beta (r + n + 1) s / beta r s
              = (((r + n) / (r + n + s)) * beta (r + n) s) / beta r s := by
                  rw [beta_add_one_eq_mul_beta (r + n) s hrn hs]
          _ = ((r + n) / (r + n + s)) * (beta (r + n) s / beta r s) := by
                simp_rw [div_eq_mul_inv]
                ac_rfl
          _ = ((r + n) / (r + n + s)) * ∏ k ∈ Finset.range n, (r + k) / (r + s + k) := by
                rw [ih]
          _ = ((r + n) / (r + s + n)) * ∏ k ∈ Finset.range n, (r + k) / (r + s + k) := by
                congr 1
                ring
          _ = ∏ k ∈ Finset.range (n + 1), (r + k) / (r + s + k) := by
                rw [Finset.prod_range_succ, mul_comm]
      simpa [Nat.cast_add, add_assoc, add_left_comm, add_comm] using hsucc

/-- For positive shapes `r` and `s`, the `n`th raw moment of `betaMeasure r s` is the
product of `(r + k) / (r + s + k)` over `k < n`. -/
lemma integral_pow_betaMeasure_eq_prod (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (n : ℕ) :
    (∫ x, x ^ n ∂betaMeasure r s) = ∏ k ∈ Finset.range n, (r + k) / (r + s + k) :=
  (integral_pow_betaMeasure_eq_beta_ratio r s hr hs n).trans (beta_ratio_eq_prod r s hr hs n)

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- If a real random variable has Beta law with positive shape parameters `r` and `s`, its
`n`th raw moment is the product of `(r + k) / (r + s + k)` over `k < n`. -/
theorem beta_moment_formula (r s : ℝ) (hr : 0 < r) (hs : 0 < s) {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (betaMeasure r s) P) (n : ℕ) :
    P[fun ω ↦ X ω ^ n] = ∏ k ∈ Finset.range n, (r + k) / (r + s + k) := by
  calc
    P[fun ω ↦ X ω ^ n] = ∫ x, x ^ n ∂betaMeasure r s := by
      simpa [Function.comp_apply] using
        hX.integral_comp (f := fun x : ℝ ↦ x ^ n)
          ((continuous_id.pow n).aestronglyMeasurable)
    _ = ∏ k ∈ Finset.range n, (r + k) / (r + s + k) :=
      integral_pow_betaMeasure_eq_prod r s hr hs n

end ProbabilityTheory
