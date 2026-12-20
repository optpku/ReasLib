/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ergodic weights for strongly convex projected subgradient

At a positive horizon `k`, the weights `2n / (k (k + 1))` are nonnegative
and sum to one over indices `0` through `k`. At horizon zero, all mass is
on the initial iterate. Extending a positive horizon to `k + 1` rescales the
old weights by `k / (k + 2)` and gives the new iterate weight `2 / (k + 2)`.

The module also proves finite-sum estimates and a weighted telescoping identity
that reduces the distance terms in the strongly convex rate proof to one
terminal remainder.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

/-- The ergodic weight `α_n^k` used in the strongly convex projected-subgradient average, with the
canonical degenerate convention `α_0^0 = 1`. For `k > 0`, this is exactly `2n / (k (k + 1))`. -/
def projected_subgradient_strongly_convex_average_weight (k n : ℕ) : ℝ :=
  if k = 0 then
    if n = 0 then 1 else 0
  else
    (2 : ℝ) * n / (k * (k + 1) : ℝ)

namespace ProjectedSubgradientErgodicNotation

/-- Scoped notation for the strongly convex ergodic weights `α_n^k`. -/
scoped notation "α[" k "](" n ")" =>
  projected_subgradient_strongly_convex_average_weight k n

end ProjectedSubgradientErgodicNotation

open scoped ProjectedSubgradientErgodicNotation

-- Proof sketch: unfold `projected_subgradient_strongly_convex_average_weight`; the displayed
-- piecewise formula is exactly the defining equation.
/-- Evaluating `projected_subgradient_strongly_convex_average_weight k n` gives the ergodic weight
`α_n^k`, with the convention `α_0^0 = 1` and `α_n^k = 2n / (k (k + 1))` for `k > 0`. -/
theorem projected_subgradient_strongly_convex_average_weight_eq (k n : ℕ) :
    α[k](n) =
      if k = 0 then
        if n = 0 then 1 else 0
      else
        (2 : ℝ) * n / (k * (k + 1) : ℝ) := by
  rfl

-- Proof sketch: unfold `projected_subgradient_strongly_convex_average_weight`; when `k = 0`, the
-- outer branch applies and the inner branch at `n = 0` gives the value `1`.
/-- The degenerate ergodic weight at `k = 0` places all mass on the initial iterate. -/
@[simp] theorem projected_subgradient_strongly_convex_average_weight_zero :
    α[0](0) = 1 := by
  -- Unfold the degenerate branch of the weight definition.
  simp [projected_subgradient_strongly_convex_average_weight]

-- Proof sketch: unfold `projected_subgradient_strongly_convex_average_weight`; the hypothesis
-- `0 < k` rules out the degenerate branch, so the definition reduces to the displayed fraction.
/-- For `k > 0`, the strongly convex ergodic weight is the explicit coefficient
`2n / (k (k + 1))`. -/
theorem projected_subgradient_strongly_convex_average_weight_eq_of_pos
    {k n : ℕ} (hk : 0 < k) :
    α[k](n) =
      (2 : ℝ) * n / (k * (k + 1) : ℝ) := by
  -- A positive `k` eliminates the exceptional `k = 0` branch.
  simp [projected_subgradient_strongly_convex_average_weight, hk.ne']

/-- For a positive horizon `k` and an index `n` in the prefix `0, …, k`, increasing the horizon to
`k + 1` rescales the ergodic weight at `n` by `k / (k + 2)`. -/
lemma stronglyConvexAverageWeightSuccPrefix {k n : ℕ} (hk : 0 < k)
    (_hn : n ∈ Finset.range (k + 1)) :
    α[k + 1](n) = ((k : ℝ) / (k + 2 : ℝ)) * α[k](n) := by
  have hkR : (k : ℝ) ≠ 0 := by
    exact_mod_cast hk.ne'
  have hk1R : (k + 1 : ℝ) ≠ 0 := by
    positivity
  have hk2R : (k + 2 : ℝ) ≠ 0 := by
    positivity
  -- Expand both weights into their explicit rational forms for positive indices.
  rw [projected_subgradient_strongly_convex_average_weight_eq_of_pos
    (k := k + 1) (n := n) (Nat.succ_pos k)]
  rw [projected_subgradient_strongly_convex_average_weight_eq_of_pos
    (k := k) (n := n) hk]
  -- Clear the denominators and normalize the resulting polynomial identity.
  field_simp [hkR, hk1R, hk2R]
  norm_num [Nat.cast_add]
  ring_nf

/-- For every horizon `k`, the new terminal index `k + 1` has ergodic weight `2 / (k + 2)` in the
average at horizon `k + 1`. -/
lemma stronglyConvexAverageWeightSuccLast (k : ℕ) :
    α[k + 1](k + 1) = ((2 : ℝ) / (k + 2 : ℝ)) := by
  have hk1R : (k + 1 : ℝ) ≠ 0 := by
    positivity
  have hk2R : (k + 2 : ℝ) ≠ 0 := by
    positivity
  -- Expand the terminal weight and cancel the common factor `k + 1`.
  rw [projected_subgradient_strongly_convex_average_weight_eq_of_pos
    (k := k + 1) (n := k + 1) (Nat.succ_pos k)]
  field_simp [hk1R, hk2R]
  norm_num [Nat.cast_add]
  ring_nf

namespace ProjectedSubgradient

/-- For a real sequence `d`, the weighted differences telescope to the single
terminal remainder `-(σ k (k + 1) / 4) d_{k+1}`. -/
theorem stronglyConvexWeightedDistanceTelescope {σ : ℝ}
    (d : ℕ → ℝ) (k : ℕ) :
    Finset.sum (Finset.range (k + 1))
        (fun n ↦
          (σ * (n : ℝ) * ((n : ℝ) - 1) / 4) * d n -
            (σ * (n : ℝ) * ((n : ℝ) + 1) / 4) * d (n + 1)) =
      -(σ * (k : ℝ) * (k + 1 : ℝ) / 4) * d (k + 1) := by
  -- The boundary terms cancel inductively, leaving only the final tail.
  induction k with
  | zero =>
      norm_num
  | succ k hk =>
      rw [Finset.sum_range_succ, hk]
      simp [Nat.cast_add, Nat.cast_one, add_assoc]
      ring

/-- The real-valued prefix sum of the integers `0, …, k` is
`k (k + 1) / 2`. -/
theorem sumRangeNatCast (k : ℕ) :
    Finset.sum (Finset.range (k + 1)) (fun n ↦ (n : ℝ)) =
      (k : ℝ) * (k + 1) / 2 := by
  have hsum_nat :
      (Finset.sum (Finset.range (k + 1)) fun n ↦ n) * 2 = (k + 1) * k := by
    simpa using Finset.sum_range_id_mul_two (k + 1)
  have hsum_twice :
      (Finset.sum (Finset.range (k + 1)) fun n ↦ (n : ℝ)) * 2 = (k + 1 : ℝ) * k := by
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (fun n : ℕ ↦ (n : ℝ)) hsum_nat
  have hsum :
      Finset.sum (Finset.range (k + 1)) (fun n ↦ (n : ℝ)) =
        (k : ℝ) * (k + 1) / 2 := by
    linarith [hsum_twice, mul_comm (k + 1 : ℝ) k]
  exact hsum

/-- The prefix sum `∑_{n=0}^k n / (n + 1)` is bounded by
`k`. -/
theorem sumNatDivSucc_le (k : ℕ) :
    Finset.sum (Finset.range (k + 1)) (fun n ↦ (n : ℝ) / (n + 1 : ℝ)) ≤ k := by
  -- Each new summand `(k + 1) / (k + 2)` is at most `1`, so the prefix sum grows by at most one.
  induction k with
  | zero =>
      norm_num
  | succ k hk =>
      rw [Finset.sum_range_succ]
      have hfrac :
          ((k + 1 : ℝ) / ((k + 1 : ℝ) + 1)) ≤ 1 := by
        have hden : 0 < ((k + 1 : ℝ) + 1) := by positivity
        exact (div_le_iff₀ hden).2 (by nlinarith)
      have hmain :
          Finset.sum (Finset.range (k + 1)) (fun n ↦ (n : ℝ) / (n + 1 : ℝ)) +
              ((k + 1 : ℝ) / ((k + 1 : ℝ) + 1)) ≤
            (k + 1 : ℝ) := by
        nlinarith [hk, hfrac]
      simpa [Nat.cast_add, Nat.cast_one] using hmain

end ProjectedSubgradient

-- Proof sketch: for `k > 0`, the preceding explicit formula gives the standard normalized
-- coefficients `2n / (k (k + 1))`; these are nonnegative and sum to `1` on `n = 0, …, k`.
/-- For `k > 0`, the strongly convex ergodic weights form a simplex on the prefix
`{0, …, k}`. -/
theorem projected_subgradient_strongly_convex_average_weights_form_simplex
    {k : ℕ} (hk : 0 < k) :
    (∀ n ∈ Finset.range (k + 1), 0 ≤ α[k](n)) ∧
      Finset.sum (Finset.range (k + 1)) (fun n ↦ α[k](n)) = 1 := by
  constructor
  · -- The explicit positive-`k` formula makes each coefficient manifestly nonnegative.
    intro n hn
    rw [projected_subgradient_strongly_convex_average_weight_eq_of_pos hk]
    positivity
  · -- Normalize the explicit coefficients and evaluate the arithmetic progression sum.
    simp_rw [projected_subgradient_strongly_convex_average_weight_eq_of_pos hk]
    have hkR : (k : ℝ) ≠ 0 := by
      exact_mod_cast hk.ne'
    have hk1R : (k + 1 : ℝ) ≠ 0 := by
      positivity
    calc
      Finset.sum (Finset.range (k + 1)) (fun n ↦ (2 : ℝ) * n / (k * (k + 1) : ℝ))
          = Finset.sum (Finset.range (k + 1))
              (fun n ↦ ((2 : ℝ) / (k * (k + 1) : ℝ)) * n) := by
              -- Pull the common denominator into a scalar factor.
              apply Finset.sum_congr rfl
              intro n hn
              field_simp [hkR, hk1R]
      _ = ((2 : ℝ) / (k * (k + 1) : ℝ)) *
            Finset.sum (Finset.range (k + 1)) (fun n ↦ (n : ℝ)) := by
            rw [← Finset.mul_sum]
      _ = ((2 : ℝ) / (k * (k + 1) : ℝ)) * ((k : ℝ) * (k + 1) / 2) := by
            rw [ProjectedSubgradient.sumRangeNatCast]
      _ = 1 := by
            field_simp [hkR, hk1R]
