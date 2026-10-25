/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Data.Real.Basic

/-! The nonnegative orthant in finite-dimensional real coordinate space. -/

/-- A vector belongs to the nonnegative orthant exactly when each of its coordinates is nonnegative. -/
public theorem mem_nonnegativeOrthant_iff (n : ℕ) {x : Fin n → ℝ} :
    x ∈ Set.Ici (0 : Fin n → ℝ) ↔ ∀ i, 0 ≤ x i := by
  simp [Pi.le_def]
