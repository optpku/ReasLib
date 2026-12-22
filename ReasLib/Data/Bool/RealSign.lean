/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Real signs indexed by Booleans

The same choice of orientation describes a Bernoulli sign, a side of a cut,
or the sign of the selected coordinate of a ball chart.
-/

@[expose] public section

namespace Bool

/-- The real sign taking `true` to `1` and `false` to `-1`. -/
noncomputable def realSign (b : Bool) : ℝ := if b then 1 else -1

theorem realSign_true : realSign true = 1 := rfl

theorem realSign_false : realSign false = -1 := rfl

theorem realSign_not (b : Bool) : realSign (!b) = -realSign b := by
  cases b <;> simp [realSign]

theorem realSign_sq (b : Bool) : realSign b ^ 2 = 1 := by
  cases b <;> simp [realSign]

theorem realSign_mul_self (b : Bool) : realSign b * realSign b = 1 := by
  rw [← pow_two, realSign_sq]

theorem realSign_ne_zero (b : Bool) : realSign b ≠ 0 := by
  cases b <;> norm_num [realSign]

/-- Recover a number from its absolute value and a compatible sign. -/
theorem realSign_mul_abs {σ : Bool} {a : ℝ} (h : 0 < realSign σ * a) :
    realSign σ * |a| = a := by
  cases σ with
  | true =>
    have ha : 0 < a := by simpa [realSign] using h
    rw [realSign_true, one_mul, abs_of_pos ha]
  | false =>
    have ha : a < 0 := by simpa [realSign] using h
    rw [realSign_false, neg_one_mul, abs_of_neg ha, neg_neg]

theorem realSign_decide {a : ℝ} :
    realSign (0 < a) = if 0 < a then (1 : ℝ) else -1 := by
  simp [realSign]

/-- Choosing the sign by positivity makes a nonzero number positive. -/
theorem realSign_mul_pos {a : ℝ} (ha : a ≠ 0) :
    0 < realSign (0 < a) * a := by
  rw [realSign_decide]
  rcases ha.lt_or_gt with h | h
  · simp [h.not_gt, h]
  · simp [h]

end Bool
