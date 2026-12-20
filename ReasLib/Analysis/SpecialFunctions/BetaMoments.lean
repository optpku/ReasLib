/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity
import ReasLib.Analysis.SpecialFunctions.ImproperIntegrals
import ReasLib.Analysis.SpecialFunctions.Pow

/-!
# Real Beta moments

The linear and cubic moments of `(1 - x)^s` on the unit interval have explicit Beta values.
Dilation transfers these evaluations to `[0, 1/c]`, and the cubic value is bounded by
the corresponding exponential moment.
-/

public section

namespace intervalIntegral

open MeasureTheory

/-- For positive `s`, the linear moment of `(1 - x)^s` on `[0, 1]` is
the Beta value `B(2, s+1) = 1 / ((s+1) * (s+2))`. -/
lemma integral_mul_rpow_one_sub {s : ℝ} (hs : 0 < s) :
    (∫ x in (0 : ℝ)..1, x * (1 - x) ^ s) = 1 / ((s + 1) * (s + 2)) := by
  have hrefl : (∫ x in (0 : ℝ)..1, x * (1 - x) ^ s)
      = ∫ x in (0 : ℝ)..1, (1 - x) * x ^ s := by
    have := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun y : ℝ => (1 - y) * y ^ s) 1
    simpa using this
  have hcongr : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      (1 - x) * x ^ s = x ^ s - x ^ (s + (1 : ℕ)) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h, Real.zero_rpow (by positivity), Real.zero_rpow (by push_cast; linarith)]
      ring
    · rw [Real.rpow_add_natCast_of_pos h]
      ring
  rw [hrefl, intervalIntegral.integral_congr hcongr]
  have hi' : IntervalIntegrable (fun x : ℝ => x ^ s) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi : IntervalIntegrable (fun x : ℝ => x ^ (s + (1 : ℕ))) volume 0 1 := by
    apply intervalIntegral.intervalIntegrable_rpow'
    push_cast
    linarith
  rw [intervalIntegral.integral_sub hi' hi, integral_rpow_zero_one (by linarith),
    integral_rpow_zero_one (by push_cast; linarith)]
  push_cast
  field_simp
  ring

/-- For positive `s`, the cubic moment of `(1 - x)^s` on `[0, 1]` is
the Beta value `B(4, s+1) = 6 / ((s+1) * (s+2) * (s+3) * (s+4))`. -/
lemma integral_cube_mul_rpow_one_sub {s : ℝ} (hs : 0 < s) :
    (∫ x in (0 : ℝ)..1, x ^ 3 * (1 - x) ^ s)
      = 6 / ((s + 1) * (s + 2) * (s + 3) * (s + 4)) := by
  have hrefl : (∫ x in (0 : ℝ)..1, x ^ 3 * (1 - x) ^ s)
      = ∫ x in (0 : ℝ)..1, (1 - x) ^ 3 * x ^ s := by
    have := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun y : ℝ => (1 - y) ^ 3 * y ^ s) 1
    simpa using this
  have hcongr : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      (1 - x) ^ 3 * x ^ s
        = x ^ s - 3 * x ^ (s + (1 : ℕ)) + 3 * x ^ (s + (2 : ℕ)) - x ^ (s + (3 : ℕ)) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h]
      rw [Real.zero_rpow (by positivity), Real.zero_rpow (by push_cast; linarith),
        Real.zero_rpow (by push_cast; linarith), Real.zero_rpow (by push_cast; linarith)]
      ring
    · rw [Real.rpow_add_natCast_of_pos h, Real.rpow_add_natCast_of_pos h, Real.rpow_add_natCast_of_pos h]
      ring
  rw [hrefl, intervalIntegral.integral_congr hcongr]
  have hi' : IntervalIntegrable (fun x : ℝ => x ^ s) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi : ∀ m : ℕ, IntervalIntegrable (fun x : ℝ => x ^ (s + (m : ℕ))) volume 0 1 := by
    intro m
    apply intervalIntegral.intervalIntegrable_rpow'
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hc : ∀ (a : ℝ) (m : ℕ),
      IntervalIntegrable (fun x : ℝ => a * x ^ (s + (m : ℕ))) volume 0 1 :=
    fun a m => (hi m).const_mul a
  rw [intervalIntegral.integral_sub ((hi'.sub (hc 3 1)).add (hc 3 2)) (hi 3),
    intervalIntegral.integral_add (hi'.sub (hc 3 1)) (hc 3 2),
    intervalIntegral.integral_sub hi' (hc 3 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [integral_rpow_zero_one (by linarith), integral_rpow_zero_one (by push_cast; linarith),
    integral_rpow_zero_one (by push_cast; linarith),
    integral_rpow_zero_one (by push_cast; linarith)]
  push_cast
  field_simp
  ring

/-- For any real exponent `s`, nonzero real scale `c`, and natural weight exponent `k`,
the substitution `x = c * t` expresses the weighted moment of `(1 - c * t)^s` over
the oriented interval from `0` to `1/c` as the unit moment divided by `c^(k+1)`. -/
theorem integral_pow_mul_rpow_one_sub_mul (s : ℝ) {c : ℝ} (hc : c ≠ 0) (k : ℕ) :
    (∫ t in (0 : ℝ)..1 / c, t ^ k * (1 - c * t) ^ s)
      = (∫ x in (0 : ℝ)..1, x ^ k * (1 - x) ^ s) / c ^ (k + 1) := by
  have h := integral_comp_mul_left (a := (0 : ℝ)) (b := 1 / c)
    (fun y : ℝ => (y / c) ^ k * (1 - y) ^ s) hc
  have hfun : (fun t : ℝ => ((c * t) / c) ^ k * (1 - c * t) ^ s)
      = fun t : ℝ => t ^ k * (1 - c * t) ^ s := by
    funext t
    rw [mul_div_cancel_left₀ t hc]
  simp only [hfun] at h
  rw [show c * (1 / c) = 1 by field_simp, mul_zero] at h
  have hg : (fun y : ℝ => (y / c) ^ k * (1 - y) ^ s)
      = fun y : ℝ => (1 / c ^ k) * (y ^ k * (1 - y) ^ s) := by
    funext y
    rw [div_pow, div_eq_inv_mul, one_div, mul_assoc]
  rw [hg, integral_const_mul] at h
  simpa only [smul_eq_mul, one_div, div_eq_inv_mul, pow_succ, mul_inv_rev, mul_assoc, one_mul]
    using h

/-- For positive `s` and `c`, the linear moment of `(1 - c * t)^s` on `[0, 1/c]`
is the Beta value `B(2, s+1)` divided by `c²`. -/
lemma integral_mul_rpow_one_sub_mul {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    (∫ t in (0 : ℝ)..1 / c, t * (1 - c * t) ^ s) = 1 / (c ^ 2 * ((s + 1) * (s + 2))) := by
  have h := integral_pow_mul_rpow_one_sub_mul s hc.ne' 1
  simp only [pow_one] at h
  rw [h, integral_mul_rpow_one_sub hs, div_div, mul_comm]

/-- For positive `s` and `c`, the cubic moment of `(1 - c * t)^s` on `[0, 1/c]`
is the Beta value `B(4, s+1)` divided by `c⁴`. -/
lemma integral_cube_mul_rpow_one_sub_mul {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    (∫ t in (0 : ℝ)..1 / c, t ^ 3 * (1 - c * t) ^ s)
      = 6 / (c ^ 4 * ((s + 1) * (s + 2) * (s + 3) * (s + 4))) := by
  rw [integral_pow_mul_rpow_one_sub_mul s hc.ne' 3, integral_cube_mul_rpow_one_sub hs,
    div_div, mul_comm]

end intervalIntegral

namespace Real

/-- For positive `s`, the cubic Beta moment `B(4, s+1)` is at most the
exponential moment `6 / s^4`. -/
lemma beta_cubic_moment_le_six_div_pow {s : ℝ} (hs : 0 < s) :
    6 / ((s + 1) * (s + 2) * (s + 3) * (s + 4)) ≤ 6 / s ^ 4 := by
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith [hs.le, sq_nonneg s, sq_nonneg (s + 1)]

end Real
