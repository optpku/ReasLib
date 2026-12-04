/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import ReasLib.Algebra.BigOperators.SummationByParts
public import ReasLib.Analysis.Series.SummationByParts
public import ReasLib.MergeRecovery.PrivateAccess

/-!
# Summability from telescoping decrements

A nonnegative real sequence is summable if its terms are bounded above
by consecutive decrements of a potential bounded below. The partial sums
are bounded by the initial potential minus its lower bound.

A second criterion allows a lagged term. An estimate of the form
`2 * a (n + 1) ≤ a n + C * (V n - V (n + 1))` gives summability by
applying the decrement criterion to the potential `a + C * V`.
-/

@[expose] public section

open scoped BigOperators

/- For two convergent real sequences, summability of one weighted difference determines the limit of the ordered partial sums of the complementary weighted difference. -/
theorem Real.source0_summable_of_nonneg_of_le_sub {V a : ℕ → ℝ} {L : ℝ}
    (hV : ∀ n, L ≤ V n) (ha : ∀ n, 0 ≤ a n)
    (hstep : ∀ n, a n ≤ V n - V (n + 1)) : Summable a := by
  apply summable_of_sum_range_le ha (c := V 0 - L)
  intro n
  calc
    ∑ i ∈ Finset.range n, a i ≤ ∑ i ∈ Finset.range n, (V i - V (i + 1)) :=
      Finset.sum_le_sum (fun i _ => hstep i)
    _ = V 0 - V n := Finset.sum_range_sub' V n
    _ ≤ V 0 - L := sub_le_sub_left (hV n) _

/- A one-step lag in a finite-length estimate is absorbed into the potential. -/
theorem Real.source0_summable_of_nonneg_of_two_mul_le_add_sub
    {a V : ℕ → ℝ} {C L : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hV : ∀ n, L ≤ V n) (hC : 0 ≤ C)
    (hstep : ∀ n, 2 * a (n+1) ≤ a n + C * (V n-V (n+1))) : Summable a := by
  have hs : Summable (fun n => a (n+1)) :=
    Real.source0_summable_of_nonneg_of_le_sub
      (V := fun n => a n + C * (V n-L)) (L := 0)
      (fun n => add_nonneg (ha n) (mul_nonneg hC (sub_nonneg.mpr (hV n))))
      (fun n => ha (n+1)) (fun n => by have h := hstep n; nlinarith)
  exact (summable_nat_add_iff 1).mp hs
