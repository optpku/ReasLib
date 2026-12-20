/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.Knapsack
public import ReasLib.Optimization.IntegerProgramming.Knapsack252
public import ReasLib.Optimization.IntegerProgramming.ZeroOne
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith

/-!
# Equivalent descriptions of a four-variable binary knapsack

On binary vectors, the knapsack with weights `(90, 35, 26, 25)` and capacity
`138` has the same feasible set as the knapsack with weights `(2, 1, 1, 1)`
and capacity `3`. Adding the three inequalities that bound the sum of the
first coordinate and any two of the other coordinates by two leaves this
binary feasible set unchanged.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.14.
-/

open scoped Matrix
public section
namespace Knapsack222
open ReasLib.Optimization.IntegerProgramming

/-- A redundant feasibility system on four real coordinates, consisting of one
    weighted inequality and three coordinate-sum inequalities. -/
def system (x : Fin 4 → ℝ) : Prop :=
  2 * x 0 + x 1 + x 2 + x 3 ≤ 3 ∧
    x 0 + x 1 + x 2 ≤ 2 ∧ x 0 + x 1 + x 3 ≤ 2 ∧ x 0 + x 2 + x 3 ≤ 2

/-- The predicate `system` unfolds to its four displayed inequalities. -/
theorem system_iff (x : Fin 4 → ℝ) :
    system x ↔ 2 * x 0 + x 1 + x 2 + x 3 ≤ 3 ∧
      x 0 + x 1 + x 2 ≤ 2 ∧ x 0 + x 1 + x 3 ≤ 2 ∧ x 0 + x 2 + x 3 ≤ 2 := by
  rfl

private lemma knapsack_iff_single_of_zero_one {x : Fin 4 → ℝ} (hbin : is_zero_one_vector x) :
    ((90 * x 0 + 35 * x 1 + 26 * x 2 + 25 * x 3 ≤ 138) ↔
      (2 * x 0 + x 1 + x 2 + x 3 ≤ 3)) := by
  rcases is_zero_one_vector.apply hbin 0 with hx0 | hx0 <;>
    rcases is_zero_one_vector.apply hbin 1 with hx1 | hx1 <;>
    rcases is_zero_one_vector.apply hbin 2 with hx2 | hx2 <;>
    rcases is_zero_one_vector.apply hbin 3 with hx3 | hx3 <;>
    constructor <;> intro h <;> linarith [h, hx0, hx1, hx2, hx3]

private lemma single_iff_system_of_zero_one {x : Fin 4 → ℝ} (hbin : is_zero_one_vector x) :
    ((2 * x 0 + x 1 + x 2 + x 3 ≤ 3) ↔ system x) := by
  rw [system_iff]
  rcases is_zero_one_vector.apply hbin 0 with hx0 | hx0 <;>
    rcases is_zero_one_vector.apply hbin 1 with hx1 | hx1 <;>
    rcases is_zero_one_vector.apply hbin 2 with hx2 | hx2 <;>
    rcases is_zero_one_vector.apply hbin 3 with hx3 | hx3
  all_goals
    constructor
    · intro h
      constructor
      · linarith [h, hx0, hx1, hx2, hx3]
      · constructor
        · linarith [h, hx0, hx1, hx2, hx3]
        · constructor
          · linarith [h, hx0, hx1, hx2, hx3]
          · linarith [h, hx0, hx1, hx2, hx3]
    · intro h
      rcases h with ⟨h0123, h012, h013, h023⟩
      linarith [h0123, h012, h013, h023, hx0, hx1, hx2, hx3]

/-- The concrete set `Knapsack252.set` equals the binary knapsack set with coefficients `(2, 1, 1, 1)` and capacity `3`. -/
theorem set_eq_single_inequality :
    Knapsack252.set = zero_one_knapsack_set (![2, 1, 1, 1] : Fin 4 → ℝ) 3 := by
  ext x
  rw [Knapsack252.mem_set_iff, mem_zero_one_knapsack_set_iff]
  constructor
  · intro hx
    have hbin : is_zero_one_vector x := (is_zero_one_vector_iff).2 hx.1
    have hsingle : 2 * x 0 + x 1 + x 2 + x 3 ≤ 3 :=
      (knapsack_iff_single_of_zero_one hbin).mp hx.2
    refine ⟨hx.1, ?_⟩
    simpa [Fin.sum_univ_four] using hsingle
  · intro hx
    have hbin : is_zero_one_vector x := (is_zero_one_vector_iff).2 hx.1
    have hsingle : 2 * x 0 + x 1 + x 2 + x 3 ≤ 3 := by
      simpa [Fin.sum_univ_four] using hx.2
    refine ⟨hx.1, ?_⟩
    simpa [Fin.sum_univ_four] using (knapsack_iff_single_of_zero_one hbin).mpr hsingle

/-- The concrete set `Knapsack252.set` equals the binary set cut out by the redundant four-inequality system. -/
theorem set_eq_redundant_system :
    Knapsack252.set = {x : Fin 4 → ℝ | is_zero_one_vector x ∧ system x} := by
  calc
    Knapsack252.set = zero_one_knapsack_set (![2, 1, 1, 1] : Fin 4 → ℝ) 3 := set_eq_single_inequality
    _ = {x : Fin 4 → ℝ | is_zero_one_vector x ∧ system x} := by
      ext x
      rw [mem_zero_one_knapsack_set_iff, Set.mem_ofPred_eq]
      constructor
      · intro hx
        have hbin : is_zero_one_vector x := (is_zero_one_vector_iff).2 hx.1
        have hsingle : 2 * x 0 + x 1 + x 2 + x 3 ≤ 3 := by
          simpa [Fin.sum_univ_four] using hx.2
        exact ⟨(is_zero_one_vector_iff).2 hx.1, (single_iff_system_of_zero_one hbin).mp hsingle⟩
      · intro hx
        have hbin : is_zero_one_vector x := hx.1
        refine ⟨(is_zero_one_vector_iff).1 hbin, ?_⟩
        simpa [Fin.sum_univ_four] using (single_iff_system_of_zero_one hbin).mpr hx.2

/-- The concrete set `Knapsack252.set` has both the simplified binary knapsack description and the displayed redundant system characterization. -/
theorem proposition :
    Knapsack252.set = zero_one_knapsack_set (![2, 1, 1, 1] : Fin 4 → ℝ) 3 ∧
      Knapsack252.set = {x : Fin 4 → ℝ | is_zero_one_vector x ∧ system x} := by
  exact ⟨set_eq_single_inequality, set_eq_redundant_system⟩

end Knapsack222
end
