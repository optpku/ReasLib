/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import Mathlib.Analysis.Normed.Group.Basic

import ReasLib.Probability.ReinforcementLearning.Data.Real.Basic

/-!
# Squared norm of a sum

Norm bounds used by the stochastic approximation arguments.
-/

open Real

variable {E : Type*} [SeminormedAddGroup E]

/-- In a seminormed additive group, the squared norm of `x + y` is at most twice the sum of
the squared norms of `x` and `y`. -/
lemma norm_add_sq_le_norm_sq_add_norm_sq (x y : E) :
  ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  grw [norm_add_le]
  simpa [mul_add] using (add_sq_le (a := ‖x‖) (b := ‖y‖))
