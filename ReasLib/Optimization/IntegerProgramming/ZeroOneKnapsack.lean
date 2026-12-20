/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Bounds.Defs
public import ReasLib.Optimization.IntegerProgramming.Knapsack

/-!
# Objectives and optimality for binary knapsack

A binary knapsack vector earns the dot product of its entries with the item
profits. This module defines the set of profits attained by feasible vectors
and characterizes optimality by feasibility and domination of every other
feasible profit. An optimal solution therefore attains the greatest element
of the profit set.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.1.
-/

open scoped Matrix

public section

namespace ZeroOneKnapsack

variable {n : ℕ}

/-- The linear objective value `c x` of a candidate `0`--`1` knapsack vector `x`. -/
def objectiveValue
    (c : Fin n → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  c ⬝ᵥ x

/-- Unfolding equation for `objectiveValue c x`. -/
theorem objectiveValue_def
    (c : Fin n → ℝ)
    (x : Fin n → ℝ) :
    objectiveValue c x = c ⬝ᵥ x := by
  rfl

/-- The attained objective-value set of the `0`--`1` knapsack problem with data `(a, b, c)`. -/
def objectiveValues
    (a : Fin n → ℝ)
    (b : ℝ)
    (c : Fin n → ℝ) : Set ℝ :=
  objectiveValue c '' zero_one_knapsack_set a b

/-- Membership in `objectiveValues a b c` means that some feasible binary vector attains `r`. -/
theorem mem_objectiveValues_iff
    (a : Fin n → ℝ)
    (b : ℝ)
    (c : Fin n → ℝ)
    (r : ℝ) :
    r ∈ objectiveValues a b c ↔
      ∃ x : Fin n → ℝ, x ∈ zero_one_knapsack_set a b ∧ objectiveValue c x = r := by
  rfl

/-- A vector `x` is an optimal solution when it is feasible and its objective value is greatest
in the attained-value set `objectiveValues a b c`. -/
def isOptimalSolution
    (a : Fin n → ℝ)
    (b : ℝ)
    (c : Fin n → ℝ)
    (x : Fin n → ℝ) : Prop :=
  x ∈ zero_one_knapsack_set a b ∧
    IsGreatest (objectiveValues a b c) (objectiveValue c x)

/-- The optimality predicate unfolds to feasibility together with greatest attained objective value. -/
theorem isOptimalSolution_iff
    (a : Fin n → ℝ)
    (b : ℝ)
    (c : Fin n → ℝ)
    (x : Fin n → ℝ) :
    isOptimalSolution a b c x ↔
      x ∈ zero_one_knapsack_set a b ∧
        IsGreatest (objectiveValues a b c) (objectiveValue c x) := by
  rfl

namespace isOptimalSolution

/-- An optimal `0`--`1` knapsack solution belongs to the feasible set. -/
theorem mem_feasibleSet
    {a : Fin n → ℝ}
    {b : ℝ}
    {c : Fin n → ℝ}
    {x : Fin n → ℝ}
    (hx : isOptimalSolution a b c x) :
    x ∈ zero_one_knapsack_set a b := by
  exact (ZeroOneKnapsack.isOptimalSolution_iff a b c x).mp hx |>.1

/-- An optimal `0`--`1` knapsack solution attains the greatest attained objective value. -/
theorem objectiveIsGreatest
    {a : Fin n → ℝ}
    {b : ℝ}
    {c : Fin n → ℝ}
    {x : Fin n → ℝ}
    (hx : isOptimalSolution a b c x) :
    IsGreatest (objectiveValues a b c) (objectiveValue c x) := by
  exact (ZeroOneKnapsack.isOptimalSolution_iff a b c x).mp hx |>.2

end isOptimalSolution

end ZeroOneKnapsack
