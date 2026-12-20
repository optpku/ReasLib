/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sums of block prefixes

Partition the natural numbers into consecutive blocks of length `q > 0`.
For each `k < K`, sum the weights from the start of its block up to and
excluding `k`. Each index occurs in at most `q` such prefixes, so the
total for nonnegative weights is at most `q` times their sum over
`Finset.range K`.
-/

public section

namespace Finset

/-- Summing prefixes since the latest refresh counts each
nonnegative summand at most `q` times. -/
theorem sum_blockPrefixes_le (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (q K : ℕ) (hq : 0 < q) :
    ∑ k ∈ Finset.range K, ∑ j ∈ Finset.Ico (k - k % q) k, a j ≤
      q * ∑ j ∈ Finset.range K, a j := by
  classical
  -- Rewrite every block prefix as a filtered sum over the common horizon.
  have interval_eq_filter (k : ℕ) (hk : k ∈ Finset.range K) :
      Finset.Ico (k - k % q) k =
        (Finset.range K).filter (fun j ↦ j ∈ Finset.Ico (k - k % q) k) := by
    have hk' : k < K := Finset.mem_range.mp hk
    ext j
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    omega
  calc
    ∑ k ∈ Finset.range K, ∑ j ∈ Finset.Ico (k - k % q) k, a j =
        ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range K,
          if j ∈ Finset.Ico (k - k % q) k then a j else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      calc
        ∑ j ∈ Finset.Ico (k - k % q) k, a j =
            ∑ j ∈ (Finset.range K).filter
              (fun j ↦ j ∈ Finset.Ico (k - k % q) k), a j :=
          congrArg (fun s : Finset ℕ ↦ ∑ j ∈ s, a j) (interval_eq_filter k hk)
        _ = ∑ j ∈ Finset.range K,
              if j ∈ Finset.Ico (k - k % q) k then a j else 0 := by
          exact Finset.sum_filter (fun j ↦ j ∈ Finset.Ico (k - k % q) k) a
    _ = ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
          if j ∈ Finset.Ico (k - k % q) k then a j else 0 := by
      rw [Finset.sum_comm]
    _ ≤ ∑ j ∈ Finset.range K, q * a j := by
      apply Finset.sum_le_sum
      intro j hj
      -- Membership forces `j < k < j + q + 1`, so at most `q` indices contribute.
      have hsubset :
          (Finset.range K).filter (fun k ↦ j ∈ Finset.Ico (k - k % q) k) ⊆
            Finset.Ioc j (j + q) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
          Finset.mem_Ioc] at hk ⊢
        have hmod : k % q < q := Nat.mod_lt k hq
        omega
      have hcard :
          ((Finset.range K).filter
            (fun k ↦ j ∈ Finset.Ico (k - k % q) k)).card ≤ q := by
        calc
          ((Finset.range K).filter
              (fun k ↦ j ∈ Finset.Ico (k - k % q) k)).card ≤
              (Finset.Ioc j (j + q)).card := Finset.card_le_card hsubset
          _ = q := by simp
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (ha j)
    _ = q * ∑ j ∈ Finset.range K, a j := by
      rw [Finset.mul_sum]

end Finset

end
