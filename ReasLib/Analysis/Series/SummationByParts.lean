/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.BigOperators.SummationByParts
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-!
# Summation by parts for real series

For two convergent real sequences, the discrete product rule relates the sums
of their weighted forward differences. Summability of one weighted difference
determines the limit of the ordered partial sums of the other, with a boundary
term given by the limiting product minus the initial product.

A nonnegative sequence dominated by the successive decreases of a bounded-below
potential is summable. A modified potential gives the same conclusion for a
one-step lag inequality, including when the inequality holds only eventually.

## References

* Terence Tao, *Analysis II*, Section 4.3.
-/

open scoped BigOperators

/-- For two convergent real sequences, summability of one weighted difference determines the limit of the ordered partial sums of the complementary weighted difference. -/
public theorem Real.tendsto_sum_range_mul_forwardDiff
    (a b : ℕ → ℝ) (A B : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B))
    (hconv : Summable (fun n : ℕ => (a (n + 1) - a n) * b n)) :
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n))
      Filter.atTop
      (nhds (A * B - a 0 * b 0 - ∑' n : ℕ, (a (n + 1) - a n) * b n)) := by
  have hprod : Filter.Tendsto (fun N : ℕ => a N * b N) Filter.atTop (nhds (A * B)) :=
    ha.mul hb
  have hsum :
      Filter.Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.range N, (a (n + 1) - a n) * b n)
        Filter.atTop
        (nhds (∑' n : ℕ, (a (n + 1) - a n) * b n)) :=
    hconv.hasSum.tendsto_sum_nat
  have hright :
      Filter.Tendsto
        (fun N : ℕ =>
          a N * b N - a 0 * b 0 - ∑ n ∈ Finset.range N, (a (n + 1) - a n) * b n)
        Filter.atTop
        (nhds (A * B - a 0 * b 0 - ∑' n : ℕ, (a (n + 1) - a n) * b n)) := by
    exact (hprod.sub tendsto_const_nhds).sub hsum
  have hEq :
      (fun N : ℕ => ∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n)) =
        (fun N : ℕ =>
          a N * b N - a 0 * b 0 - ∑ n ∈ Finset.range N, (a (n + 1) - a n) * b n) := by
    funext N
    have hfinite := Finset.sum_range_forwardDiff_mul a b N
    linarith
  simpa [hEq] using hright

/-- For convergent real sequences, a prescribed sum of the complementary weighted difference yields the infinite summation-by-parts identity. -/
public theorem Real.tsum_forwardDiff_mul_eq_of_hasSum
    (a b : ℕ → ℝ) (A B S : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B))
    (hconv : Summable (fun n : ℕ => (a (n + 1) - a n) * b n))
    (hhasSumForward : HasSum (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) S) :
    (∑' n : ℕ, (a (n + 1) - a n) * b n) =
      A * B - a 0 * b 0 - S := by
  have hpartial := Real.tendsto_sum_range_mul_forwardDiff a b A B ha hb hconv
  have hforward :
      Filter.Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n))
        Filter.atTop
        (nhds S) :=
    hhasSumForward.tendsto_sum_nat
  have hlimitEq :
      A * B - a 0 * b 0 - ∑' n : ℕ, (a (n + 1) - a n) * b n = S :=
    tendsto_nhds_unique hpartial hforward
  linarith

/-- For two convergent real sequences with both weighted differences summable, their sums satisfy summation by parts. -/
public theorem Real.tsum_forwardDiff_mul_eq
    (a b : ℕ → ℝ) (A B : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B))
    (hconv : Summable (fun n : ℕ => (a (n + 1) - a n) * b n))
    (hsummableForward : Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n))) :
    (∑' n : ℕ, (a (n + 1) - a n) * b n) =
      A * B - a 0 * b 0 - ∑' n : ℕ, a (n + 1) * (b (n + 1) - b n) := by
  have hhasSumForward :
      HasSum (fun n : ℕ => a (n + 1) * (b (n + 1) - b n))
        (∑' n : ℕ, a (n + 1) * (b (n + 1) - b n)) :=
    hsummableForward.hasSum
  exact Real.tsum_forwardDiff_mul_eq_of_hasSum
    a b A B (∑' n : ℕ, a (n + 1) * (b (n + 1) - b n)) ha hb hconv hhasSumForward

/-- A lower bound on a potential makes every nonnegative sequence dominated by its
successive decreases summable. The bound need not be zero. -/
public theorem Real.summable_of_nonneg_of_le_sub {V a : ℕ → ℝ} {L : ℝ}
    (hV : ∀ n, L ≤ V n) (ha : ∀ n, 0 ≤ a n)
    (hstep : ∀ n, a n ≤ V n - V (n + 1)) : Summable a := by
  apply summable_of_sum_range_le ha (c := V 0 - L)
  intro n
  calc
    ∑ i ∈ Finset.range n, a i ≤ ∑ i ∈ Finset.range n, (V i - V (i + 1)) :=
      Finset.sum_le_sum (fun i _ => hstep i)
    _ = V 0 - V n := Finset.sum_range_sub' V n
    _ ≤ V 0 - L := sub_le_sub_left (hV n) _

/-- A one-step lag in a finite-length estimate is absorbed into the potential. -/
public theorem Real.summable_of_nonneg_of_two_mul_le_add_sub
    {a V : ℕ → ℝ} {C L : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hV : ∀ n, L ≤ V n) (hC : 0 ≤ C)
    (hstep : ∀ n, 2 * a (n+1) ≤ a n + C * (V n-V (n+1))) : Summable a := by
  have hs : Summable (fun n => a (n+1)) :=
    Real.summable_of_nonneg_of_le_sub
      (V := fun n => a n + C * (V n-L)) (L := 0)
      (fun n => add_nonneg (ha n) (mul_nonneg hC (sub_nonneg.mpr (hV n))))
      (fun n => ha (n+1)) (fun n => by have h := hstep n; nlinarith)
  exact (summable_nat_add_iff 1).mp hs

/-- A two-step bound by the drop of an eventually nonnegative potential makes the
tail of a nonnegative step sequence summable. -/
public theorem Real.summable_of_eventually_two_mul_le_add_sub {d P : ℕ → ℝ} {C : ℝ}
    (hd : ∀ j, 0 ≤ d j) (hC : 0 ≤ C) (hP : ∀ᶠ j in Filter.atTop, 0 ≤ P j)
    (hDrop : ∀ᶠ j in Filter.atTop, 2 * d (j + 1) ≤ d j + C * (P j - P (j + 1))) :
    Summable (fun j ↦ d (j + 1)) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hP.and hDrop)
  have hTail : Summable (fun j ↦ d (j + N)) :=
    Real.summable_of_nonneg_of_two_mul_le_add_sub (V := fun j ↦ P (j + N)) (L := 0)
      (fun j ↦ hd (j + N)) (fun j ↦ (hN _ (Nat.le_add_left N j)).1) hC
      (fun j ↦ by simpa only [Nat.add_right_comm j 1 N] using (hN _ (Nat.le_add_left N j)).2)
  have hSummable : Summable d := (summable_nat_add_iff N).mp hTail
  exact (summable_nat_add_iff 1).mpr hSummable
