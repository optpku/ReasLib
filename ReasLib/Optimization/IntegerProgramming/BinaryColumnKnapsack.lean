/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import ReasLib.Optimization.IntegerProgramming.ZeroOne

/-!
# Disaggregating a binary knapsack constraint

For a binary family `y` of size `n` and a binary variable `z`, the single
inequality `n * z + ∑ i, y i ≤ n` implies `z + y i ≤ 1` at every coordinate.
With `z = 1 - x` for a binary variable `x`, these inequalities give the
assignment bounds `y i ≤ x`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.10.1.
-/

open scoped BigOperators

public section

namespace ReasLib.Optimization.IntegerProgramming

private lemma not_both_one_of_binary_cardinality_knapsack
    {ι : Type*} [Fintype ι]
    {z : ℝ}
    {y : ι → ℝ}
    (hy_binary : is_zero_one_family y)
    (hknapsack : (Fintype.card ι : ℝ) * z + ∑ k : ι, y k ≤ Fintype.card ι)
    (i : ι)
    (hz1 : z = 1)
    (hyi1 : y i = 1) :
    False := by
  classical
  have htail_nonneg : 0 ≤ (Finset.univ.erase i).sum y := by
    exact Finset.sum_nonneg fun j _ ↦ by
      rcases is_zero_one_family.apply hy_binary j with hj0 | hj1
      · simp [hj0]
      · simp [hj1]
  have hsum_lb : 1 ≤ ∑ k : ι, y k := by
    calc
      1 = y i := by rw [hyi1]
      _ ≤ (Finset.univ.erase i).sum y + y i := le_add_of_nonneg_left htail_nonneg
      _ = ∑ k : ι, y k := by
        exact Finset.sum_erase_add (s := Finset.univ) (f := y) (Finset.mem_univ i)
  rw [hz1] at hknapsack
  linarith

/-- For a finite binary family, a cardinality-weighted knapsack constraint
implies each coordinate disaggregation `z + y i ≤ 1`. -/
theorem cover_disaggregation_of_binary_cardinality_knapsack
    {ι : Type*} [Fintype ι]
    {z : ℝ}
    {y : ι → ℝ}
    (hz_binary : z = 0 ∨ z = 1)
    (hy_binary : is_zero_one_family y)
    (hknapsack : (Fintype.card ι : ℝ) * z + ∑ k : ι, y k ≤ Fintype.card ι)
    (i : ι) :
    z + y i ≤ 1 := by
  rcases hz_binary with hz0 | hz1
  · rw [hz0]
    rcases is_zero_one_family.apply hy_binary i with hyi0 | hyi1
    · rw [hyi0]
      norm_num
    · rw [hyi1]
      norm_num
  · rcases is_zero_one_family.apply hy_binary i with hyi0 | hyi1
    · rw [hz1, hyi0]
      norm_num
    · exact False.elim (not_both_one_of_binary_cardinality_knapsack hy_binary hknapsack i hz1 hyi1)

/-- Every coordinate satisfies the cardinality-knapsack disaggregation. -/
theorem cover_disaggregation_of_binary_cardinality_knapsack_all
    {ι : Type*} [Fintype ι]
    {z : ℝ}
    {y : ι → ℝ}
    (hz_binary : z = 0 ∨ z = 1)
    (hy_binary : is_zero_one_family y)
    (hknapsack : (Fintype.card ι : ℝ) * z + ∑ k : ι, y k ≤ Fintype.card ι) :
    ∀ i, z + y i ≤ 1 := by
  intro i
  exact cover_disaggregation_of_binary_cardinality_knapsack hz_binary hy_binary hknapsack i

/-- If `z = 1 - x` and `x` is binary, the cardinality-knapsack constraint
implies the assignment bound `y i ≤ x`. -/
theorem assignment_le_of_binary_cardinality_knapsack
    {ι : Type*} [Fintype ι]
    {x z : ℝ}
    {y : ι → ℝ}
    (hx_binary : x = 0 ∨ x = 1)
    (hy_binary : is_zero_one_family y)
    (hz_eq : z = 1 - x)
    (hknapsack : (Fintype.card ι : ℝ) * z + ∑ k : ι, y k ≤ Fintype.card ι)
    (i : ι) :
    y i ≤ x := by
  have hz_binary : z = 0 ∨ z = 1 := by
    rcases hx_binary with hx0 | hx1
    · right
      rw [hz_eq, hx0]
      norm_num
    · left
      rw [hz_eq, hx1]
      norm_num
  have hdisagg : z + y i ≤ 1 :=
    cover_disaggregation_of_binary_cardinality_knapsack hz_binary hy_binary hknapsack i
  rw [hz_eq] at hdisagg
  linarith

/-- Every coordinate obeys the assignment bound under `z = 1 - x`. -/
theorem assignment_le_of_binary_cardinality_knapsack_all
    {ι : Type*} [Fintype ι]
    {x z : ℝ}
    {y : ι → ℝ}
    (hx_binary : x = 0 ∨ x = 1)
    (hy_binary : is_zero_one_family y)
    (hz_eq : z = 1 - x)
    (hknapsack : (Fintype.card ι : ℝ) * z + ∑ k : ι, y k ≤ Fintype.card ι) :
    ∀ i, y i ≤ x := by
  intro i
  exact assignment_le_of_binary_cardinality_knapsack hx_binary hy_binary hz_eq hknapsack i

end ReasLib.Optimization.IntegerProgramming

end
