/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Set.Defs

/-! The positive orthant in finite-dimensional real coordinate space. -/

/-- The positive orthant `ℝ^n_{++}` in `Fin n → ℝ`: the set of vectors whose coordinates are all strictly positive. -/
public def positiveOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ))

/-- A vector belongs to the positive orthant exactly when each of its coordinates is positive. -/
public theorem mem_positiveOrthant_iff (n : ℕ) {x : Fin n → ℝ} :
    x ∈ positiveOrthant n ↔ ∀ i, 0 < x i := by
  simp [positiveOrthant]
