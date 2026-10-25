/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section

universe u

noncomputable section

variable {E : Type u} [NormedAddCommGroup E]

/-- For a positive parameter `μ`, the Huber function equals `(1 / (2 * μ)) ‖x‖²` on the
closed ball `‖x‖ ≤ μ` and `‖x‖ - μ / 2` outside that ball. -/
def huber_function (μ : Set.Ioi (0 : ℝ)) : E → ℝ :=
  fun x ↦ if ‖x‖ ≤ μ then (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) else ‖x‖ - μ / 2

/-- Evaluating the Huber function gives its defining piecewise radial formula. -/
@[simp] theorem huber_function_apply (μ : Set.Ioi (0 : ℝ)) (x : E) :
    huber_function μ x =
      if ‖x‖ ≤ μ then (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) else ‖x‖ - μ / 2 :=
  rfl

/-- The Huber function is the function given by its piecewise radial formula. -/
@[simp] theorem huber_function_def (μ : Set.Ioi (0 : ℝ)) :
    (huber_function μ : E → ℝ) =
      fun x ↦ if ‖x‖ ≤ μ then (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) else ‖x‖ - μ / 2 :=
  rfl

/-- On the closed ball `‖x‖ ≤ μ`, the Huber function agrees with its quadratic branch. -/
theorem huber_function_of_norm_le (μ : Set.Ioi (0 : ℝ)) {x : E} (hx : ‖x‖ ≤ μ) :
    huber_function μ x = (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) := by
  simp [huber_function, hx]

/-- Outside the closed ball `‖x‖ ≤ μ`, the Huber function equals `‖x‖ - μ / 2`. -/
theorem huber_function_of_mu_lt_norm (μ : Set.Ioi (0 : ℝ)) {x : E} (hx : μ < ‖x‖) :
    huber_function μ x = ‖x‖ - μ / 2 := by
  simp [huber_function, not_le_of_gt hx]
