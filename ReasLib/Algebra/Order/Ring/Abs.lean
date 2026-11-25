module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Real.Sign
public import Mathlib.Tactic.Ring

@[expose] public section

/-- The absolute difference between consecutive powers of minus one is two in a linearly
ordered ring. -/
theorem abs_neg_one_pow_sub_pow_succ {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedRing R] (n : ℕ) : |(-1 : R) ^ n - (-1 : R) ^ (n + 1)| = 2 := by
  rw [pow_succ, mul_neg_one, sub_neg_eq_add, ← mul_two, abs_mul,
    abs_neg_one_pow, abs_two, one_mul]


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

/-- Multiplying a real difference by its sign gives the absolute difference. -/
theorem sub_mul_sign_eq_abs_sub (f0 f1 : ℝ) :
    (f0 - f1) * Real.sign (f0 - f1) = |f1 - f0| := by
  rw [abs_sub_comm f1 f0]
  rcases lt_trichotomy (f0 - f1) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg, mul_neg_one]
  · simp [hzero]
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, mul_one]

end Real

end
