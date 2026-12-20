/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Real power weights

A midpoint weight factors into two square roots. The other lemmas transfer
scalar estimates to quadratic estimates with a shifted power weight.
-/

public section

namespace Real

/-- A power weight absorbs a logarithm at the cost of any positive shift. -/
lemma log_mul_rpow_le {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) (p : ℝ) :
    log x * x ^ p ≤ x ^ (p + ε) / ε := by
  rw [rpow_add hx, mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (log_le_rpow_div hx.le hε) (rpow_nonneg hx.le _)

/-- A logarithm at a comparable scale may be absorbed into a shifted power.
The coefficient records the scale change. -/
lemma mul_log_le_rpow_of_le_mul {x y c ε : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hle : y ≤ c * x) (hε : 0 < ε) :
    x * log y ≤ c ^ ε / ε * x ^ (1 + ε) := by
  have h := log_mul_rpow_le (mul_pos hc hx) hε 1
  rw [rpow_one, mul_rpow hc.le hx.le, rpow_add hc, rpow_one] at h
  refine (mul_le_mul_of_nonneg_left (log_le_log hy hle) hx.le).trans ?_
  apply le_of_mul_le_mul_left _ hc
  convert h using 1 <;> ring

variable {w x y C D : ℝ}

lemma rpow_mid_eq_sqrt_mul_sqrt (hw : 0 < w) (a b : ℝ) :
    w ^ ((a + b) / 2) = √(w ^ a) * √(w ^ b) := by
  rw [← Real.sqrt_mul (Real.rpow_nonneg hw.le _), ← Real.rpow_add hw,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hw.le, mul_one_div]

lemma rpow_eq_sqrt_mul_sqrt (hw : 0 < w) {a b c : ℝ} (h : a + b = 2 * c) :
    w ^ c = √(w ^ a) * √(w ^ b) := by
  rw [← rpow_mid_eq_sqrt_mul_sqrt hw, h, mul_div_cancel_left₀ _ two_ne_zero]

lemma rpow_add_mul_sq_le (hw : 0 < w) (a b : ℝ)
    (h : w ^ b * x ^ 2 ≤ C * y ^ 2) :
    w ^ (a + b) * x ^ 2 ≤ C * (w ^ a * y ^ 2) := by
  rw [Real.rpow_add hw, mul_assoc, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hw.le a)

lemma rpow_add_two_mul_sq_le (hw : 0 < w) (a : ℝ) (hx : 0 ≤ x)
    (h : w * x ≤ C * y) :
    w ^ (a + 2) * x ^ 2 ≤ C ^ 2 * (w ^ a * y ^ 2) := by
  apply rpow_add_mul_sq_le hw
  rw [Real.rpow_two, ← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hw.le hx) h _

lemma mul_sq_le_of_mul_le (hw : 0 ≤ w) (hx : 0 ≤ x)
    (h₁ : x ≤ C * y) (h₂ : w * x ≤ D * y) :
    w * x ^ 2 ≤ (C * D) * y ^ 2 := by
  rw [sq, sq, ← mul_assoc w, mul_comm C, mul_mul_mul_comm D C]
  exact mul_le_mul h₂ h₁ hx ((mul_nonneg hw hx).trans h₂)

end Real
