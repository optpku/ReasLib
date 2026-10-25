/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Sort

@[expose] public section

namespace Function

noncomputable section

variable {n : ℕ}

/-- The decreasing rearrangement of the coordinates of `x`, obtained by sorting the coordinate
list in weakly decreasing order and reading it back as a vector in `ℝ^n`. -/
def descendingRearrangement (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (((List.ofFn x).mergeSort (· ≥ ·)).getD i 0)

scoped postfix:max "↓" => Function.descendingRearrangement

/-- Evaluating `descendingRearrangement x` returns the corresponding entry of the decreasingly
sorted coordinate list of `x`. -/
theorem descendingRearrangement_apply (x : Fin n → ℝ) (i : Fin n) :
    descendingRearrangement x i = (((List.ofFn x).mergeSort (· ≥ ·)).getD i 0) := by
  rfl

end

end Function
