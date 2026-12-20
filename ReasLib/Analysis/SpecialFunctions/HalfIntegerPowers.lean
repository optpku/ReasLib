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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tangent bounds for half-integer powers

The tangent line to the square root at a positive square bounds the square root
and gives a polynomial majorant for half-integer powers of a nonnegative real.
-/

public section

namespace Real

variable {q w : ℝ}

/-- For `q ≥ 0` and `w > 0`, the tangent line to the square root at `w ^ 2`
gives `√q ≤ q / (2 * w) + w / 2`. -/
lemma sqrt_le_tangent (hq : 0 ≤ q) (hw : 0 < w) : Real.sqrt q ≤ q / (2 * w) + w / 2 := by
  have hrw : q / (2 * w) + w / 2 = (q + w ^ 2) / (2 * w) := by field_simp
  rw [hrw, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt q - w), Real.sq_sqrt hq]

/-- For a nonnegative real base `q`, a natural exponent `k`, and a positive scale `w`,
the half-integer power `q ^ (k + 1/2)` is bounded by `q ^ k * (q / (2 * w) + w / 2)`. -/
lemma rpow_add_half_le (hq : 0 ≤ q) (k : ℕ) (hw : 0 < w) :
    q ^ ((k : ℝ) + 1 / 2) ≤ q ^ k * (q / (2 * w) + w / 2) := by
  rcases hq.lt_or_eq with h | h
  · have he : q ^ ((k : ℝ) + 1 / 2) = q ^ k * Real.sqrt q := by
      rw [Real.rpow_add h, Real.rpow_natCast, Real.sqrt_eq_rpow]
    rw [he]
    exact mul_le_mul_of_nonneg_left (sqrt_le_tangent hq hw) (pow_nonneg hq k)
  · rw [← h, Real.zero_rpow (by positivity)]
    refine mul_nonneg (pow_nonneg le_rfl k) ?_
    rw [zero_div]
    linarith

end Real
