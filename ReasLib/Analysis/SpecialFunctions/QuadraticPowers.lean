/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import ReasLib.Algebra.Order.Ring.Quadratic
import ReasLib.Analysis.SpecialFunctions.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real powers of normalized quadratics

Real powers of a normalized quadratic are continuous for nonnegative exponents.
Multiplying by a natural power of the variable gives a continuous, interval-integrable function.
The completed square gives a pointwise bound by a chord power and a first-order remainder.
-/

public section

namespace Real

/-- For real coefficients `c` and `A`, a natural weight `k`, and a nonnegative real
exponent `e`, the function `t ↦ t ^ k * normalizedQuadratic c A t ^ e` is continuous
on ℝ and hence interval integrable. -/
lemma continuous_pow_mul_normalizedQuadratic_rpow (c A : ℝ) (k : ℕ) {e : ℝ} (he : 0 ≤ e) :
    Continuous fun t : ℝ => t ^ k * normalizedQuadratic c A t ^ e := by
  have hQ : Continuous fun t : ℝ => normalizedQuadratic c A t := by
    simp only [normalizedQuadratic]
    fun_prop
  have hk : Continuous fun t : ℝ => t ^ k := by fun_prop
  exact hk.mul ((Real.continuous_rpow_const he).comp hQ)

/-- If `c² ≤ A`, `0 ≤ 1 - c * t`, and `1 ≤ r`, the normalized quadratic to the
power `r` is bounded by the chord to the power `2 * r` plus the completed-square
remainder weighted by `r` and the quadratic to the power `r - 1`. -/
theorem normalizedQuadratic_rpow_le_chord_add {c A t r : ℝ}
    (hfeas : c ^ 2 ≤ A) (hchord : 0 ≤ 1 - c * t) (hr : 1 ≤ r) :
    normalizedQuadratic c A t ^ r ≤
      (1 - c * t) ^ (2 * r) + r * ((A - c ^ 2) * t ^ 2) *
        normalizedQuadratic c A t ^ (r - 1) := by
  have hrem : 0 ≤ (A - c ^ 2) * t ^ 2 := mul_nonneg (sub_nonneg.mpr hfeas) (sq_nonneg _)
  have hq := normalizedQuadratic_nonneg hfeas t
  rcases eq_or_lt_of_le hq with hzero | hpos
  · rw [← hzero, Real.zero_rpow (by linarith : r ≠ 0)]
    exact add_nonneg (Real.rpow_nonneg hchord _)
      (mul_nonneg (mul_nonneg (by linarith) hrem) (Real.rpow_nonneg (le_refl 0) _))
  · have hsum := normalizedQuadratic_eq_sq_add c A t
    have hsum_pos : 0 < (1 - c * t) ^ 2 + (A - c ^ 2) * t ^ 2 := by
      rwa [← hsum]
    have h := Real.rpow_add_le_of_one_le (sq_nonneg (1 - c * t)) hsum_pos hr
    rw [← hsum] at h
    have hpow : (1 - c * t) ^ (2 * r) = ((1 - c * t) ^ 2) ^ r := by
      simpa only [Nat.cast_ofNat] using (Real.rpow_natCast_mul hchord 2 r)
    rw [hpow]
    exact h

end Real
