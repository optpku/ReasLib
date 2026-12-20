/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Ring

/-! # Quadratic bounds for sums, differences and linear combinations -/

public section


variable {E : Type*} [SeminormedAddGroup E]

/-- In a seminormed additive group, the squared norm of `x + y` is at most twice the sum of
the squared norms of `x` and `y`. -/
lemma norm_add_sq_le_norm_sq_add_norm_sq (x y : E) :
  ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  exact h.trans (by simpa [mul_add] using (add_sq_le (a := ‖x‖) (b := ‖y‖)))

lemma norm_sub_sq_le_two_mul (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  simpa only [sub_eq_add_neg, norm_neg, mul_add] using
    norm_add_sq_le_norm_sq_add_norm_sq x (-y)

lemma norm_smul_add_smul_sq_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : ℝ) (v w : V) :
    ‖a • v + b • w‖ ^ 2 ≤ 2 * (a ^ 2 * ‖v‖ ^ 2) + 2 * (b ^ 2 * ‖w‖ ^ 2) := by
  simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using
    norm_add_sq_le_norm_sq_add_norm_sq (a • v) (b • w)
