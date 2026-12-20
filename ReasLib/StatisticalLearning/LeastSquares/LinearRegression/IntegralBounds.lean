/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.Analysis.SpecialFunctions.LogIntegralBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Scaled logarithmic integral bound

Rescaling the unit logarithmic integral gives a bound on the interval from zero to a
positive radius, normalized by the sample size and dimension.
-/

open MeasureTheory

namespace intervalIntegral

/-- (1/√n) δ * ∫₀^1 √(d * log(1+2/u)) du ≤ 2δ√(d/n) -/
private theorem normalized_sqrt_log_integral_le
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {δ : ℝ} (hδ : 0 < δ) :
    (n : ℝ)⁻¹.sqrt * (δ * ∫ u in (0 : ℝ)..1, Real.sqrt (d * Real.log (1 + 2 / u))) ≤
    2 * δ * Real.sqrt ((d : ℝ) / n) := by
  -- Factor out √d from the integral
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_sqrt_factor : ∀ u, Real.sqrt (d * Real.log (1 + 2 / u)) =
      Real.sqrt d * Real.sqrt (Real.log (1 + 2 / u)) := fun u => by
    by_cases hlog : 0 ≤ Real.log (1 + 2 / u)
    · exact Real.sqrt_mul (Nat.cast_nonneg d) _
    · push Not at hlog
      have h1 : Real.sqrt (d * Real.log (1 + 2 / u)) = 0 := by
        apply Real.sqrt_eq_zero'.mpr
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) (le_of_lt hlog)
      have h2 : Real.sqrt (Real.log (1 + 2 / u)) = 0 := by
        apply Real.sqrt_eq_zero'.mpr
        exact le_of_lt hlog
      simp [h1, h2]
  simp_rw [h_sqrt_factor]
  rw [intervalIntegral.integral_const_mul]
  -- Rearrange: √(n⁻¹) * (δ * (√d * ∫...)) = δ * √(d/n) * ∫...
  have h_rearrange : (n : ℝ)⁻¹.sqrt * (δ * (Real.sqrt d * ∫ u in (0 : ℝ)..1,
      Real.sqrt (Real.log (1 + 2 / u)))) =
      δ * Real.sqrt ((d : ℝ) / n) * ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u)) := by
    have hsqrt_div : Real.sqrt ((d : ℝ) / n) = Real.sqrt d / Real.sqrt n := by
      rw [Real.sqrt_div (Nat.cast_nonneg d)]
    have hsqrt_inv : (n : ℝ)⁻¹.sqrt = 1 / Real.sqrt n := by
      rw [Real.sqrt_inv n, one_div]
    rw [hsqrt_inv, hsqrt_div]
    ring
  rw [h_rearrange]
  -- Apply the integral bound
  have hint := integral_sqrt_log_one_add_two_div_lt_two
  have hcalc : δ * Real.sqrt ((d : ℝ) / n) * ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u))
      < 2 * δ * Real.sqrt ((d : ℝ) / n) := by
    calc δ * Real.sqrt ((d : ℝ) / n) * ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u))
        < δ * Real.sqrt ((d : ℝ) / n) * 2 := by
          apply mul_lt_mul_of_pos_left hint
          apply mul_pos hδ
          apply Real.sqrt_pos.mpr
          exact div_pos hd_pos hn_pos
        _ = 2 * δ * Real.sqrt ((d : ℝ) / n) := by ring
  exact le_of_lt hcalc

/-- For positive natural n and d and positive real δ, the scaled logarithmic integral
(1/√n) ∫₀^δ √(d * log(1 + 2δ/s)) ds is at most 2δ√(d/n).

The substitution s = δu gives δ times the integral of √(d * log(1 + 2/u))
over the unit interval. Factoring out √d reduces the estimate to the unit bound by 2. -/
theorem scaled_sqrt_log_integral_le {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    (n : ℝ)⁻¹.sqrt * ∫ s in (0 : ℝ)..δ, Real.sqrt (d * Real.log (1 + 2 * δ / s)) ≤
    2 * δ * Real.sqrt ((d : ℝ) / n) := by
  -- Step 1: Change of variables via s = δu, so ∫₀^δ f(s) ds = δ ∫₀^1 f(δu) du
  have h_cov : ∫ s in (0 : ℝ)..δ, Real.sqrt (↑d * Real.log (1 + 2 * δ / s)) =
      δ * ∫ u in (0 : ℝ)..1, Real.sqrt (↑d * Real.log (1 + 2 * δ / (δ * u))) := by
    have := @intervalIntegral.mul_integral_comp_mul_left 0 1
        (fun s => Real.sqrt (↑d * Real.log (1 + 2 * δ / s))) δ
    simp only [mul_zero, mul_one] at this
    exact this.symm
  -- Step 2: Simplify 2δ/(δu) = 2/u on (0, 1]
  have h_simp : ∫ u in (0 : ℝ)..1, Real.sqrt (↑d * Real.log (1 + 2 * δ / (δ * u))) =
      ∫ u in (0 : ℝ)..1, Real.sqrt (↑d * Real.log (1 + 2 / u)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro u ⟨hu_pos, _⟩
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ
    field_simp
  -- Combine and apply normalized_sqrt_log_integral_le
  rw [h_cov, h_simp]
  exact normalized_sqrt_log_integral_le hn hd hδ

end intervalIntegral
