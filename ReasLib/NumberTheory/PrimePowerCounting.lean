/-
Copyright (c) 2024 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.NumberTheory.Chebyshev

/-!
# Counting prime powers

The nonprime powers contribute at least log 2 each to the difference
between Chebyshev's ψ and θ. Their number is therefore O(√N). Combining
this with the explicit upper bound for the prime counting function gives
a uniform estimate for all prime powers.
-/

@[expose] public section
open Finset Filter Asymptotics
open scoped Chebyshev ArithmeticFunction.vonMangoldt

namespace Chebyshev

/-- The contribution of a proper prime power is the logarithm of its base. -/
theorem card_nonprime_primePowers_mul_log_le (N : ℕ) :
    (#((range N).filter fun n ↦ IsPrimePow n ∧ ¬ n.Prime) : ℝ) * Real.log 2 ≤
      ψ N - θ N := by
  rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, ← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum (g := fun n ↦ Λ n) ?_).trans (sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg))
  · intro n hn
    have h := (mem_filter.mp hn).2.1
    rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left h]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (Nat.minFac_prime h.ne_one).two_le)
  · intro n hn
    obtain ⟨h, hp, hn⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hp.ne_zero, (mem_range.mp h).le⟩, hn⟩

/-- Uniform square-root bound, including N = 0. -/
theorem card_nonprime_primePowers_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      (#((range N).filter fun n ↦ IsPrimePow n ∧ ¬ n.Prime) : ℝ) ≤ C * Real.sqrt N := by
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max C 0 / Real.log 2, by positivity, fun N ↦ ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  exact ((card_nonprime_primePowers_mul_log_le N).trans (hC N)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

end Chebyshev

namespace Nat

/-- Prime powers in a range, with a constant valid for every cutoff. -/
theorem card_range_filter_isPrimePow_le :
    ∃ C : ℝ, ∀ N : ℕ,
      (#((range N).filter IsPrimePow) : ℝ) ≤ C * (N / Real.log N) := by
  obtain ⟨C, hC, h⟩ := Chebyshev.card_nonprime_primePowers_le
  refine ⟨2 * (Real.log 4 + 1 + C), fun N ↦ ?_⟩
  rcases le_or_gt N 1 with hN | hN
  · interval_cases N <;> simp [not_isPrimePow_zero]
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hs : Real.sqrt N ≤ 2 * (N / Real.log N) := by
    rw [← mul_div_assoc, le_div_iff₀ (Real.log_pos hN')]
    have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (zero_lt_one.trans hN'))
    rw [Real.log_sqrt (Nat.cast_nonneg N)] at hl
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg N), Real.sqrt_nonneg N,
      mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg N)]
  have hp := Chebyshev.pi_le_log4_mul_div hN'
  rw [Nat.floor_natCast, Real.log_sqrt (Nat.cast_nonneg N)] at hp
  have hu : (range N).filter IsPrimePow ⊆
      N.primesLE ∪ ((range N).filter fun n ↦ IsPrimePow n ∧ ¬ n.Prime) := by
    intro n hn
    obtain ⟨hn, hpow⟩ := mem_filter.mp hn
    by_cases hprime : n.Prime
    · exact mem_union_left _ (mem_primesLE.mpr ⟨(mem_range.mp hn).le, hprime⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn, hpow, hprime⟩)
  have hm := (card_le_card hu).trans (card_union_le _ _)
  rw [primesLE_card_eq_primeCounting] at hm
  refine (Nat.cast_le (α := ℝ) |>.mpr hm).trans ?_
  rw [Nat.cast_add]
  refine (_root_.add_le_add hp (h N)).trans ?_
  rw [show Real.log 4 * N / (Real.log N / 2) =
    2 * Real.log 4 * (N / Real.log N) by ring]
  linarith [mul_le_mul_of_nonneg_left hs hC]

/-- The prime power count has order at most N/log N for any filter on ℕ. -/
theorem card_isPrimePow_isBigO (l : Filter ℕ) :
    (fun N ↦ (#((range N).filter IsPrimePow) : ℝ)) =O[l]
      fun N ↦ N / Real.log N := by
  obtain ⟨C, h⟩ := card_range_filter_isPrimePow_le
  refine IsBigO.of_bound C (Eventually.of_forall fun N ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg]
  · exact h N
  · rcases eq_or_ne N 0 with rfl | hN
    · simp
    · exact div_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hN))

theorem card_range_filter_prime_isBigO (l : Filter ℕ) :
    (fun N ↦ (#((range N).filter Nat.Prime) : ℝ)) =O[l]
      fun N ↦ N / Real.log N := by
  refine (Asymptotics.isBigO_of_le l ?_).trans (card_isPrimePow_isBigO l)
  intro N
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
  refine card_le_card fun n hn ↦ ?_
  exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.isPrimePow⟩

end Nat
