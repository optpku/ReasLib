/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Source: https://github.com/openai/math
The two real cast estimates are adapted from the following files
at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
* lean/OAI/MathematicalPhysics/AlternatingFlow/ExpNames.lean
* lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/CenterPaths.lean
-/

module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Absolute differences and one-sided slopes

Consecutive powers of `-1` in a linearly ordered ring have absolute difference
`2`. Over the reals, the triangle inequality combines two half-error bounds
and bounds the absolute value of a point within distance one of a given center.
Factoring a difference of squares then bounds it by `(2 * |c| + 1) * |x - c|`
when `|x - c| < 1`.

The real absolute-value function is affine along each one-sided step that stays
on the same side of zero. The two slopes agree with `Real.sign` away from zero
and take the values `-1` on the left and `1` on the right at zero. Multiplying
a difference by its sign gives its absolute value, and any multiplier of
absolute value at most one gives a product bounded above by that value.
-/

@[expose] public section

/-- The absolute difference between consecutive powers of minus one is two in a linearly
ordered ring. -/
theorem abs_neg_one_pow_sub_pow_succ {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedRing R] (n : ℕ) : |(-1 : R) ^ n - (-1 : R) ^ (n + 1)| = 2 := by
  rw [pow_succ, mul_neg_one, sub_neg_eq_add, ← mul_two, abs_mul,
    abs_neg_one_pow, abs_two, one_mul]

/-- A rational number has absolute value at most the absolute value of its numerator. -/
lemma Rat.abs_cast_le_natAbs_num (q : ℚ) : |(q : ℝ)| ≤ q.num.natAbs := by
  have h : (q.den : ℝ) ≥ 1 := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, abs_div, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_self (Nat.cast_nonneg _) h

/-- The real images of distinct natural numbers are at least one unit apart. -/
theorem Nat.one_le_abs_cast_sub_cast {k l : ℕ} (hkl : k ≠ l) :
    (1 : ℝ) ≤ |(k : ℝ) - l| := by
  rcases lt_or_gt_of_ne hkl with h | h
  · have h' : (k : ℝ) + 1 ≤ l := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_abs.mpr (Or.inr (by linarith))
  · have h' : (l : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_abs.mpr (Or.inl (by linarith))

namespace Real

/-- If two successive absolute differences are less than half of ε, their combined difference is less than ε. -/
lemma abs_sub_lt_of_add {a b c ε : ℝ} (h₁ : |a - b| < ε / 2)
    (h₂ : |b - c| < ε / 2) : |a - c| < ε := by
  have htriangle : |a - c| ≤ |a - b| + |b - c| := by
    have := abs_add_le (a - b) (b - c)
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  have hsum : |a - b| + |b - c| < ε := by
    have := add_lt_add h₁ h₂
    have hhalf : ε / 2 + ε / 2 = ε := by ring
    simpa [hhalf] using this
  exact lt_of_le_of_lt htriangle hsum

/-- A real number within distance one of c has absolute value at most |c| + 1. -/
lemma abs_le_of_abs_sub_lt_one {x c : ℝ} (h : |x - c| < 1) : |x| ≤ |c| + 1 := by
  have htriangle : |x| ≤ |x - c| + |c| := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      (abs_add_le (x - c) c)
  have hle : |x - c| ≤ 1 := le_of_lt h
  have hsum : |x - c| + |c| ≤ 1 + |c| := by
    simpa [add_comm] using add_le_add_right hle |c|
  have hsum' : |x - c| + |c| ≤ |c| + 1 := by simpa [add_comm] using hsum
  exact htriangle.trans hsum'

/-- Within distance one of c, the square difference is bounded by (2 * |c| + 1) times the distance. -/
lemma abs_sq_sub_bound {x c : ℝ} (h : |x - c| < 1) :
    |x ^ 2 - c ^ 2| ≤ (2 * |c| + 1) * |x - c| := by
  have habsx : |x| ≤ |c| + 1 := abs_le_of_abs_sub_lt_one h
  have hx_add : |x + c| ≤ |x| + |c| := by
    simpa using abs_add_le x c
  have hx_sum : |x| + |c| ≤ (|c| + 1) + |c| := by
    simpa [add_comm, add_left_comm, add_assoc] using add_le_add_right habsx |c|
  have hx_sum' : (|c| + 1) + |c| = 2 * |c| + 1 := by ring
  have hx_bound : |x + c| ≤ 2 * |c| + 1 := by
    have := le_trans hx_add hx_sum
    simpa [hx_sum', add_comm, add_left_comm, add_assoc] using this
  have hnonneg : 0 ≤ |x - c| := abs_nonneg _
  have hmul : |x - c| * |x + c| ≤ |x - c| * (2 * |c| + 1) :=
    mul_le_mul_of_nonneg_left hx_bound hnonneg
  have hfactor : x ^ 2 - c ^ 2 = (x - c) * (x + c) := by
    simpa [mul_comm] using (sq_sub_sq x c)
  calc
    |x ^ 2 - c ^ 2|
        = |(x - c) * (x + c)| := by
            simp [hfactor]
    _ = |x - c| * |x + c| := by
            simp [abs_mul]
    _ ≤ |x - c| * (2 * |c| + 1) := hmul
    _ = (2 * |c| + 1) * |x - c| := by
            simp [mul_comm]

/-- Multiplying a real difference by a scalar of absolute value at most one gives
a product bounded above by the absolute difference. -/
theorem sub_mul_le_abs_sub_of_abs_le_one (f0 f1 m : ℝ) (hm : |m| ≤ 1) :
    (f0 - f1) * m ≤ |f1 - f0| := by
  calc
    (f0 - f1) * m ≤ |(f0 - f1) * m| := le_abs_self _
    _ = |f0 - f1| * |m| := by rw [abs_mul]
    _ ≤ |f0 - f1| * 1 := mul_le_mul_of_nonneg_left hm (abs_nonneg _)
    _ = |f0 - f1| := mul_one _
    _ = |f1 - f0| := abs_sub_comm _ _

/-- The right slope of absolute value, equal to `1` at zero. -/
noncomputable def absRightSlope (z : ℝ) : ℝ := if z < 0 then -1 else 1

/-- The left slope of absolute value, equal to `-1` at zero. -/
noncomputable def absLeftSlope (z : ℝ) : ℝ := if 0 < z then 1 else -1

/-- The absolute value after a nonnegative right step that does not cross zero is linear
with slope `absRightSlope z`. -/
lemma abs_add_eq_add_absRightSlope_mul (z t : ℝ) (ht : 0 ≤ t)
    (htle : z < 0 → t ≤ -z) :
    |z + t| = |z| + absRightSlope z * t := by
  by_cases hz : z < 0
  · have hzt : z + t ≤ 0 := by linarith [htle hz]
    have hsign : absRightSlope z = -1 := by
      simp [absRightSlope, hz]
    have habs : |z| = -z := abs_of_neg hz
    have habs2 : |z + t| = -(z + t) := abs_of_nonpos hzt
    simp [habs, habs2, hsign, add_comm]
  · have hz' : 0 ≤ z := le_of_not_gt hz
    have hzt : 0 ≤ z + t := by linarith
    have hsign : absRightSlope z = 1 := by
      simp [absRightSlope, hz]
    have habs : |z| = z := abs_of_nonneg hz'
    have habs2 : |z + t| = z + t := abs_of_nonneg hzt
    simp [habs, habs2, hsign]

/-- The absolute value after a nonnegative left step that does not cross zero is linear
with slope `absLeftSlope z`. -/
lemma abs_sub_eq_sub_absLeftSlope_mul (z t : ℝ) (ht : 0 ≤ t)
    (htle : 0 < z → t ≤ z) :
    |z - t| = |z| - absLeftSlope z * t := by
  by_cases hz : 0 < z
  · have hzt : 0 ≤ z - t := by linarith [htle hz]
    have hsign : absLeftSlope z = 1 := by
      simp [absLeftSlope, hz]
    have habs : |z| = z := abs_of_pos hz
    have habs2 : |z - t| = z - t := abs_of_nonneg hzt
    calc
      |z - t| = z - t := habs2
      _ = |z| - absLeftSlope z * t := by
        simp [habs, hsign]
  · have hz' : z ≤ 0 := le_of_not_gt hz
    have hzt : z - t ≤ 0 := by linarith [ht]
    have hsign : absLeftSlope z = -1 := by
      simp [absLeftSlope, hz]
    have habs : |z| = -z := abs_of_nonpos hz'
    have habs2 : |z - t| = -(z - t) := abs_of_nonpos hzt
    calc
      |z - t| = -(z - t) := habs2
      _ = -z + t := by ring
      _ = |z| - absLeftSlope z * t := by
        simp [habs, hsign, sub_eq_add_neg, add_comm]

/-- Multiplying a real difference by its sign gives the absolute difference. -/
theorem sub_mul_sign_eq_abs_sub (f0 f1 : ℝ) :
    (f0 - f1) * Real.sign (f0 - f1) = |f1 - f0| := by
  rw [abs_sub_comm f1 f0]
  rcases lt_trichotomy (f0 - f1) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg, mul_neg_one]
  · simp [hzero]
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, mul_one]

/-- One-sided signs agree with `Real.sign` away from zero (right derivative). -/
lemma absRightSlope_eq_sign_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    Real.absRightSlope z = Real.sign z := by
  by_cases hzneg : z < 0
  · simp [Real.absRightSlope, hzneg, Real.sign_of_neg hzneg]
  · have hzpos : 0 < z := lt_of_le_of_ne (le_of_not_gt hzneg) (Ne.symm hz)
    simp [Real.absRightSlope, hzneg, Real.sign_of_pos hzpos]

/-- One-sided signs agree with `Real.sign` away from zero (left derivative). -/
lemma absLeftSlope_eq_sign_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    Real.absLeftSlope z = Real.sign z := by
  by_cases hzpos : 0 < z
  · simp [Real.absLeftSlope, hzpos, Real.sign_of_pos hzpos]
  · have hzneg : z < 0 := lt_of_le_of_ne (le_of_not_gt hzpos) hz
    simp [Real.absLeftSlope, hzpos, Real.sign_of_neg hzneg]

end Real

end
