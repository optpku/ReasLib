/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open scoped BigOperators

variable {r : ℕ}

/-- The Ky Fan `k`-functional on a finite real vector is the sum of the `k` largest absolute
values, counted with multiplicity. -/
noncomputable def ky_fan_vector_function (k : ℕ) (x : Fin r → ℝ) : ℝ :=
  (((List.ofFn fun i : Fin r ↦ |x i|).mergeSort fun a b ↦ decide (a ≥ b)).take k).sum

/-- Unfolding `ky_fan_vector_function` gives the sorted-list formula for the sum of the `k`
largest absolute values. -/
@[simp] theorem ky_fan_vector_function_def (k : ℕ) (x : Fin r → ℝ) :
    ky_fan_vector_function k x =
      (((List.ofFn fun i : Fin r ↦ |x i|).mergeSort fun a b ↦ decide (a ≥ b)).take k).sum := by
  rfl

/-- On an antitone nonnegative finite vector, the Ky Fan functional is the sum of the first
`k` entries. -/
theorem ky_fan_vector_function_of_antitone_nonneg (k : ℕ) (v : Fin r → ℝ)
    (hv : Antitone v) (h_nonneg : ∀ i, 0 ≤ v i) :
    ky_fan_vector_function k v = ∑ i : Fin r with i.1 < k, v i := by
  -- Replace absolute values by the entries themselves using nonnegativity.
  have habs : (List.ofFn fun i : Fin r ↦ |v i|) = List.ofFn v := by
    exact congrArg List.ofFn (funext fun i ↦ abs_of_nonneg (h_nonneg i))
  -- The tuple is already weakly decreasing, so the merge sort is the identity.
  have hsorted : List.Pairwise (fun a b : ℝ ↦ a ≥ b) (List.ofFn v) := by
    simpa using hv.sortedGE_ofFn.pairwise
  rw [ky_fan_vector_function_def, habs]
  rw [List.mergeSort_eq_self (r := (· ≥ ·)) hsorted, List.sum_take_ofFn]
