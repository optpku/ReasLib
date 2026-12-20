/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Nat.Log

/-!
# Logarithmic bounds for repeated halving

A sequence of positive natural numbers that at least halves at every step has
at most `Nat.log2 (u 0)` such steps. After `i` steps, the value multiplied by
`2 ^ i` is at most the starting value, so positivity bounds the number of steps.

For a boundary whose non-axis segments each give a halving step, at most three
additional axis segments raise the total bound to `3 + Nat.log2 (u 0)`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.4.
-/

@[expose] public section

namespace Nat

/-- A positive natural-number sequence that at least halves at every counted update has at most
`Nat.log2 (u 0)` counted updates. -/
theorem halvingStepCount_le_log2
    (u : ℕ → ℕ) (halvingCount : ℕ) (hu0 : 1 ≤ u 0)
    (hstep : ∀ i < halvingCount, 1 ≤ u (i + 1) ∧ 2 * u (i + 1) ≤ u i) :
    halvingCount ≤ Nat.log2 (u 0) := by
  have scaledHalvingBound : ∀ i ≤ halvingCount, 2 ^ i * u i ≤ u 0 := by
    intro i hi
    induction i with
    | zero =>
        simpa only [Nat.pow_zero, Nat.one_mul] using Nat.le_refl (u 0)
    | succ i ih =>
        have hi_lt : i < halvingCount := Nat.lt_of_succ_le hi
        calc
          2 ^ (i + 1) * u (i + 1) = 2 ^ i * (2 * u (i + 1)) := by
            simp only [Nat.pow_succ, Nat.mul_assoc]
          _ ≤ 2 ^ i * u i := Nat.mul_le_mul_left _ (hstep i hi_lt).2
          _ ≤ u 0 := ih (Nat.le_of_lt hi_lt)
  have hterminal : 1 ≤ u halvingCount := by
    cases halvingCount with
    | zero => simpa only using hu0
    | succ i => exact (hstep i (Nat.lt_succ_self i)).1
  have hpow : 2 ^ halvingCount ≤ u 0 := by
    calc
      2 ^ halvingCount = 2 ^ halvingCount * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ halvingCount * u halvingCount := Nat.mul_le_mul_left _ hterminal
      _ ≤ u 0 := scaledHalvingBound halvingCount (Nat.le_refl _)
  have hu0_ne : u 0 ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hu0)
  exact (Nat.le_log2 hu0_ne).2 hpow

/-- If positive natural-number parameters halve at each non-axis step and there are at most three
axis steps, the total number of steps is bounded by three plus the binary logarithm of the initial
parameter. -/
theorem boundarySegmentCount_le_three_add_log2
    (u : ℕ → ℕ) (nonAxisSegments axisSegments : ℕ) (hu0 : 1 ≤ u 0)
    (hstep : ∀ i < nonAxisSegments, 1 ≤ u (i + 1) ∧ u (i + 1) ≤ u i / 2)
    (haxis : axisSegments ≤ 3) :
    nonAxisSegments + axisSegments ≤ 3 + Nat.log2 (u 0) := by
  have doubleStep : ∀ i < nonAxisSegments,
      1 ≤ u (i + 1) ∧ 2 * u (i + 1) ≤ u i := by
    intro i hi
    refine ⟨(hstep i hi).1, ?_⟩
    simpa only [Nat.mul_comm] using
      (Nat.le_div_iff_mul_le Nat.zero_lt_two).1 (hstep i hi).2
  have hnonAxis : nonAxisSegments ≤ Nat.log2 (u 0) :=
    halvingStepCount_le_log2 u nonAxisSegments hu0 doubleStep
  calc
    nonAxisSegments + axisSegments ≤ nonAxisSegments + 3 :=
      Nat.add_le_add_left haxis nonAxisSegments
    _ ≤ Nat.log2 (u 0) + 3 := Nat.add_le_add_right hnonAxis 3
    _ = 3 + Nat.log2 (u 0) := Nat.add_comm _ _

end Nat

end
