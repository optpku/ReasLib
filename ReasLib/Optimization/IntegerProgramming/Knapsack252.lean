/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import ReasLib.Optimization.IntegerProgramming.Knapsack
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Basic

/-!
# A four-item binary knapsack

This module defines the binary knapsack with weights `(90, 35, 26, 25)` and
capacity `138`. It gives an explicit membership criterion requiring every
coordinate to be zero or one and the weighted sum to be at most `138`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.14.
-/

public section

namespace Knapsack252

/-- The coefficient vector `(90, 35, 26, 25)` from the exercise knapsack constraint. -/
def weights : Fin 4 → ℝ
  | ⟨0, _⟩ => 90
  | ⟨1, _⟩ => 35
  | ⟨2, _⟩ => 26
  | ⟨3, _⟩ => 25

/-- The knapsack capacity `138` from the exercise. -/
def capacity : ℝ := 138

/-- The exercise `0`--`1` knapsack set on four real-valued coordinates with weights
`(90, 35, 26, 25)` and capacity `138`. -/
def set : Set (Fin 4 → ℝ) :=
  zero_one_knapsack_set weights capacity

/-- Unfolding equation for the concrete coefficient vector. -/
theorem weights_def :
    weights =
      fun i : Fin 4 ↦
        match i with
        | ⟨0, _⟩ => 90
        | ⟨1, _⟩ => 35
        | ⟨2, _⟩ => 26
        | ⟨3, _⟩ => 25 := by
  rfl

/-- Unfolding equation for the concrete capacity. -/
theorem capacity_eq : capacity = 138 := by
  rfl

/-- Membership in `set` is equivalent to binary coordinates and the weighted inequality
`90 * x 0 + 35 * x 1 + 26 * x 2 + 25 * x 3 ≤ 138`. -/
theorem mem_set_iff
    {x : Fin 4 → ℝ} :
    x ∈ set ↔
      (∀ i : Fin 4, x i = 0 ∨ x i = 1) ∧
        ((90 : ℝ) * x 0 + 35 * x 1 + 26 * x 2 + 25 * x 3 ≤ 138) := by
  rw [set, mem_zero_one_knapsack_set_iff]
  simp [weights, capacity, Fin.sum_univ_succ, add_assoc]

end Knapsack252
