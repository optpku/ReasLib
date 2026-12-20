/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Min Cui, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
# A counterexample to interchanging limits and infinite sums

A bounded nonnegative array has one entry equal to `1` in each row, at the
column whose index is one more than the row index. Each row is summable with
sum `1`, and each fixed column tends to `0` as the row index grows. The limit
of the row sums is `1` while the sum of the pointwise limits is `0`.

## References

* Terence Tao, *Analysis II*, Section 8.2.
-/

open scoped Topology

public section

/-- Rewrite the shifted diagonal term into Kronecker-delta
form. -/
private lemma shiftedDiagonal_term_eq
    (n m : ℕ) :
    (((if m + 1 = n + 1 then (1 : NNReal) else 0) : NNReal) : ℝ) =
      (((if m = n then (1 : NNReal) else 0) : NNReal) : ℝ) := by
  by_cases h : m = n
  · subst h
    simp
  · simp [h]

/-- Each row of the diagonal indicator has sum `1`. -/
private lemma diagonalRow_hasSum_one
    (n : ℕ) :
    HasSum (fun m : ℕ => (((if m = n then (1 : NNReal) else 0) : NNReal) : ℝ)) 1 := by
  have hzero :
      ∀ m : ℕ, m ≠ n →
        (((if m = n then (1 : NNReal) else 0) : NNReal) : ℝ) = 0 := by
    intro m hm
    simp [hm]
  have hsingle :
      HasSum
        (fun m : ℕ => (((if m = n then (1 : NNReal) else 0) : NNReal) : ℝ))
        ((((if n = n then (1 : NNReal) else 0) : NNReal) : ℝ)) := by
    exact hasSum_single n hzero
  simpa using hsingle

/-- Each fixed column converges pointwise to `0`. -/
private lemma diagonalColumn_tendsto_zero
    (m : ℕ) :
    Filter.Tendsto
      (fun n : ℕ => (((if n = m then (1 : NNReal) else 0) : NNReal) : ℝ))
      Filter.atTop (nhds 0) := by
  have hevent :
      ∀ᶠ n : ℕ in Filter.atTop,
        (0 : ℝ) = (((if n = m then (1 : NNReal) else 0) : NNReal) : ℝ) := by
    refine Filter.eventually_atTop.2 ?_
    refine ⟨m + 1, ?_⟩
    intro n hn
    have hne : n ≠ m := by
      intro hnm
      exact Nat.not_succ_le_self m (hnm ▸ hn)
    simp [hne]
  exact Filter.Tendsto.congr' hevent tendsto_const_nhds

/-- The row sums converge to `1`. -/
private lemma diagonalRowSum_tendsto_one :
    Filter.Tendsto
      (fun n : ℕ => ∑' m : ℕ, (((if m = n then (1 : NNReal) else 0) : NNReal) : ℝ))
      Filter.atTop (nhds 1) := by
  have hEventuallyEq :
      (fun _ : ℕ => (1 : ℝ)) =ᶠ[Filter.atTop]
        (fun n : ℕ => ∑' m : ℕ, (((if m = n then (1 : NNReal) else 0) : NNReal) : ℝ)) := by
    refine Filter.Eventually.of_forall ?_
    intro n
    symm
    exact (diagonalRow_hasSum_one n).tsum_eq
  exact Filter.Tendsto.congr' hEventuallyEq tendsto_const_nhds

/-- There exists a bounded function `f : ℕ × ℕ → ℝ≥0` such that
(i) for every `n`, the series `∑_{m=1}^∞ f(n,m)` converges;
(ii) for every `m`, the limit `lim_{n→∞} f(n,m)` exists;
(iii) nevertheless, the limit of row sums is not equal to the sum of pointwise limits. -/
theorem exists_bounded_rows_tsum_ne_tsum_pointwiseLimit :
    ∃ f : ℕ × ℕ → NNReal,
      (∃ C : NNReal, ∀ n m : ℕ, f (n, m) ≤ C) ∧
      (∀ n : ℕ, Summable (fun m : ℕ => (f (n, m + 1) : ℝ))) ∧
      (∀ m : ℕ, ∃ l : ℝ, Filter.Tendsto (fun n : ℕ => (f (n, m + 1) : ℝ)) Filter.atTop (nhds l)) ∧
      (∃ g : ℕ → ℝ,
        (∀ m : ℕ, Filter.Tendsto (fun n : ℕ => (f (n, m + 1) : ℝ)) Filter.atTop (nhds (g m))) ∧
        Summable g ∧
        (∃ L : ℝ,
          Filter.Tendsto (fun n : ℕ => ∑' m : ℕ, (f (n, m + 1) : ℝ)) Filter.atTop (nhds L) ∧
          L ≠ ∑' m : ℕ, g m)) := by
  let f : ℕ × ℕ → NNReal := fun p => if p.2 = p.1 + 1 then 1 else 0
  refine ⟨f, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨(1 : NNReal), ?_⟩
    intro n m
    by_cases h : m = n + 1
    · simp [f, h]
    · simp [f, h]
  · intro n
    have hrow : HasSum (fun m : ℕ => (f (n, m + 1) : ℝ)) 1 := by
      simpa [f, shiftedDiagonal_term_eq] using
        (diagonalRow_hasSum_one n)
    exact hrow.summable
  · intro m
    refine ⟨0, ?_⟩
    simpa [f, shiftedDiagonal_term_eq, eq_comm] using
      (diagonalColumn_tendsto_zero m)
  · refine ⟨fun _ : ℕ => (0 : ℝ), ?_, ?_, ?_⟩
    · intro m
      simpa [f, shiftedDiagonal_term_eq, eq_comm] using
        (diagonalColumn_tendsto_zero m)
    · exact summable_zero
    · refine ⟨1, ?_, ?_⟩
      · simpa [f, shiftedDiagonal_term_eq] using
          diagonalRowSum_tendsto_one
      · rw [tsum_zero (L := SummationFilter.unconditional ℕ)]
        exact one_ne_zero
