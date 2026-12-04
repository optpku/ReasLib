/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Sums of adjacent terms

For a nonnegative real sequence, sum each term from index one through the end
of a finite prefix together with its predecessor. The resulting sum is bounded
by the initial term plus twice the sum over the remaining indices, and hence
by twice the full prefix sum.
-/

public section

open scoped BigOperators

namespace Finset

/-- Adjoining preceding terms of a nonnegative
sequence costs at most its initial term and one additional sampled sum. -/
theorem sum_adjacent_le_first_add_two_mul (a : ℕ → ℝ) (K : ℕ) (hK : 2 ≤ K)
    (ha : ∀ k, 0 ≤ a k) :
    (∑ k ∈ Finset.Icc 1 (K - 1), (a k + a (k - 1))) ≤
      a 0 + 2 * ∑ k ∈ Finset.Icc 1 (K - 1), a k := by
  -- Normalize the closed interval to the half-open interval used by range sums.
  have hinterval : Finset.Icc 1 (K - 1) = Finset.Ico 1 K := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hshift :
      (∑ k ∈ Finset.Icc 1 (K - 1), a (k - 1)) =
        ∑ k ∈ Finset.range (K - 1), a k := by
    rw [hinterval, Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    omega
  have hrange :
      (∑ k ∈ Finset.range (K - 1), a k) ≤ ∑ k ∈ Finset.range K, a k := by
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun k _ _ ↦ ha k)
  have hrangeSplit :
      (∑ k ∈ Finset.range K, a k) =
        a 0 + ∑ k ∈ Finset.Icc 1 (K - 1), a k := by
    rw [hinterval, Finset.sum_range_eq_add_Ico a (by omega)]
  -- Split the adjacent sum and use nonnegativity to enlarge the shifted range.
  rw [Finset.sum_add_distrib, hshift]
  linarith

/-- Adjacent pairs of any nonnegative moment sequence
are bounded by twice its full prefix sum. -/
theorem sum_adjacent_le_two_mul_sum_range
    (a : ℕ → ℝ) (K : ℕ) (hK : 2 ≤ K) (ha : ∀ k, 0 ≤ a k) :
    (∑ k ∈ Finset.Icc 1 (K - 1), (a k + a (k - 1))) ≤
      2 * ∑ k ∈ Finset.range K, a k := by
  have hinterval : Icc 1 (K - 1) = Ico 1 K := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  have hrange : (∑ k ∈ range K, a k) = a 0 + ∑ k ∈ Icc 1 (K - 1), a k := by
    rw [hinterval, sum_range_eq_add_Ico a (by omega)]
  rw [hrange]
  linarith [sum_adjacent_le_first_add_two_mul a K hK ha, ha 0]

end Finset

end
