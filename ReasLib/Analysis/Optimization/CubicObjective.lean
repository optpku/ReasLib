/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Positivity

/-!
# Cubically regularized objectives

Cubic regularization adds the penalty `(δ / 3) * ‖x - x₀‖ ^ 3` to a real-valued
objective, where `x₀` is the reference point. For a nonnegative parameter `δ`,
the regularized objective pointwise bounds the original objective from above.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 4.
-/

@[expose] public section

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E]

/-- The cubically regularized objective associated to `f`, the reference point
`x₀`, and the parameter `δ` is the function `x ↦ f x + (δ / 3) * ‖x - x₀‖^3`. -/
def cubicallyRegularizedObjective
    (f : E → ℝ) (δ : ℝ) (x0 : E) : E → ℝ :=
  fun x ↦ f x + (δ / 3) * ‖x - x0‖ ^ (3 : ℕ)

/-- Evaluating the cubically regularized objective at `x` adds the defining cubic penalty
centered at `x₀` to `f x`. -/
@[simp]
theorem cubicallyRegularizedObjective_apply
    (f : E → ℝ) (δ : ℝ) (x0 x : E) :
    cubicallyRegularizedObjective f δ x0 x =
      f x + (δ / 3) * ‖x - x0‖ ^ (3 : ℕ) :=
  rfl

/-- A nonnegative cubic regularization parameter can only increase the objective value. -/
theorem le_cubicRegularizedObjective_of_nonneg
    (f : E → ℝ) (x0 x : E) {δ : ℝ} (hδ : 0 ≤ δ) :
    f x ≤ cubicallyRegularizedObjective f δ x0 x := by
  rw [cubicallyRegularizedObjective_apply]
  exact le_add_of_nonneg_right (by positivity)
