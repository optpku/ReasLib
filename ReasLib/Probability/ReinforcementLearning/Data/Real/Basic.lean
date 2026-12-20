/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Real square-root bound

A real arithmetic estimate for stochastic approximation.
-/

namespace Real

/-- The square root of a nonnegative real `x` is at most `1 + x`. -/
lemma sqrt_le_one_add {x : ℝ} (hx : 0 ≤ x) : √x ≤ 1 + x := by
  have : 0 ≤ (√x - 1) ^ 2 := by apply sq_nonneg
  rw [sub_sq] at this
  rw [Real.sq_sqrt hx] at this
  linarith

end Real
