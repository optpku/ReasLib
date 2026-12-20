/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Order.LiminfLimsup
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

import Mathlib.Tactic.Ring

/-!
# Cesàro averages of real sequences

Pointwise Cesàro averages are defined for both zero-based and positive-index
prefixes. Deleting a fixed number of initial summands while keeping the
original denominator changes the average by a quantity tending to zero,
so its limit inferior and limit superior are preserved.

The normalized term `u (n + 1) / (n + 1)` is the difference between two
successive positive-index averages after scaling the earlier one by
`n / (n + 1)`. It tends to zero whenever the averages converge.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 2, 5, and 12.
-/

public section

open Filter
open scoped BigOperators Topology

variable {Ω : Type*}

/-- The Cesàro average of the first `n + 1` positive-index terms of a pointwise real sequence. -/
@[expose] noncomputable def Cesaro.average (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.Icc 1 (n + 1), X i ω) / (n + 1 : ℝ)

/-- The positive-index Cesàro average is the sum over `[1, n + 1]` divided by `n + 1`. -/
theorem Cesaro.average_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Cesaro.average X n ω = (∑ i ∈ Finset.Icc 1 (n + 1), X i ω) / (n + 1 : ℝ) := rfl

/-- The zero-based Cesàro average of the first `n + 1` coordinates of a real-valued process. -/
@[expose] noncomputable def Cesaro.prefixAverage (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), X i ω

/-- The zero-based Cesàro average is the sum over coordinates `0` through `n` multiplied by
the inverse of `n + 1`. -/
theorem Cesaro.prefixAverage_def (X : ℕ → Ω → ℝ) (n : ℕ) :
    Cesaro.prefixAverage X n =
      fun ω ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), X i ω := rfl

/-- The Cesàro average obtained by deleting the first `N` summands but
keeping the original denominator `n + 1`. -/
@[expose] noncomputable def Cesaro.tailAverage (X : ℕ → Ω → ℝ) (N n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.Icc (N + 1) (n + 1), X i ω) / (n + 1 : ℝ)

/-- The difference between a Cesàro average and its fixed-prefix truncation tends to zero.
Eventually the difference is the sum of the omitted prefix divided by `n + 1`. -/
theorem Cesaro.tendsto_average_sub_tail (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    Tendsto (fun n ↦ Cesaro.average X n ω - Cesaro.tailAverage X N n ω) atTop (nhds 0) := by
  let prefixSum := ∑ i ∈ Finset.Icc 1 N, X i ω
  have h_event :
      (fun n ↦ Cesaro.average X n ω - Cesaro.tailAverage X N n ω) =ᶠ[atTop]
        fun n : ℕ ↦ prefixSum / (n + 1 : ℝ) := by
    refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have hsum :
        (∑ i ∈ Finset.Icc 1 N, X i ω) + ∑ i ∈ Finset.Icc (N + 1) (n + 1), X i ω =
          ∑ i ∈ Finset.Icc 1 (n + 1), X i ω := by
      rw [← Finset.Ico_add_one_right_eq_Icc 1 N,
        ← Finset.Ico_add_one_right_eq_Icc (N + 1) (n + 1),
        ← Finset.Ico_add_one_right_eq_Icc 1 (n + 1)]
      exact Finset.sum_Ico_consecutive (fun i ↦ X i ω) (m := 1) (n := N + 1) (k := n + 2)
        (Nat.succ_le_succ (Nat.zero_le N))
        (Nat.le_trans (Nat.succ_le_succ hn) (Nat.le_succ (n + 1)))
    have hden : (n + 1 : ℝ) ≠ 0 := by positivity
    -- Once `n ≥ N`, the sum splits into the fixed prefix and the tail block with the same
    -- denominator.
    change Cesaro.average X n ω - Cesaro.tailAverage X N n ω = prefixSum / (n + 1 : ℝ)
    rw [Cesaro.average_apply, Cesaro.tailAverage]
    field_simp [hden]
    linarith [hsum, show prefixSum = ∑ i ∈ Finset.Icc 1 N, X i ω from rfl]
  have h_prefix_nat :
      Tendsto (fun n : ℕ ↦ prefixSum / (((n + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
    exact (tendsto_const_div_atTop_nhds_zero_nat prefixSum).comp (Filter.tendsto_add_atTop_nat 1)
  have h_prefix :
      Tendsto (fun n : ℕ ↦ prefixSum / (n + 1 : ℝ)) atTop (nhds 0) := by
    simpa using h_prefix_nat
  exact h_prefix.congr' h_event.symm

/-- Deleting finitely many summands from the numerator of the Cesàro
averages does not change their `liminf` or `limsup`. -/
theorem Cesaro.extrema_eq_tail (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    liminf (fun n ↦ Cesaro.average X n ω) atTop =
      liminf (fun n ↦ Cesaro.tailAverage X N n ω) atTop ∧
    limsup (fun n ↦ Cesaro.average X n ω) atTop =
      limsup (fun n ↦ Cesaro.tailAverage X N n ω) atTop := by
  -- The prefix discrepancy tends to zero, so the previous stability lemma applies.
  exact Real.liminf_limsup_eq_of_sub
    (fun n ↦ Cesaro.average X n ω) (fun n ↦ Cesaro.tailAverage X N n ω)
    (Cesaro.tendsto_average_sub_tail X N ω)

/-- The normalized `(n + 1)`st term is the difference between the successive Cesàro
average and the previous average scaled by `n / (n + 1)`. -/
lemma Cesaro.normalized_term_eq_succ_average_sub_scaled_average
    (u : ℕ → ℝ) (n : ℕ) :
    u (n + 1) / (n + 1 : ℝ) =
      (∑ i ∈ Finset.range (n + 1), u (i + 1)) / (n + 1 : ℝ) -
        ((n : ℝ) / (n + 1 : ℝ)) * ((∑ i ∈ Finset.range n, u (i + 1)) / n) := by
  cases n with
  | zero =>
      -- Proof comment: the first average has one summand and the zeroth average is empty.
      simp
  | succ k =>
      -- Proof comment: expand the last term of the longer average and simplify algebraically.
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hk' : ((k : ℝ) + 2) ≠ 0 := by positivity
      rw [Finset.sum_range_succ]
      push_cast
      field_simp [hk, hk']
      ring

/-- If the Cesàro averages of a real sequence starting at index one converge, then
the normalized terms `u (n + 1) / (n + 1)` tend to zero. -/
theorem Cesaro.tendsto_normalized_term_of_tendsto_average
    (u : ℕ → ℝ) {a : ℝ}
    (havg : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, u (i + 1)) / n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ u (n + 1) / (n + 1 : ℝ)) atTop (𝓝 0) := by
  let avg : ℕ → ℝ := fun n ↦ (∑ i ∈ Finset.range n, u (i + 1)) / n
  have havg_succ : Tendsto (fun n : ℕ ↦ avg (n + 1)) atTop (𝓝 a) := by
    -- Proof comment: shifting the averaging index preserves the same `atTop` limit.
    exact havg.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 1) := by
    -- Proof comment: the deterministic prefactor converges to `1`.
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ))
  have hscaled : Tendsto (fun n : ℕ ↦ ((n : ℝ) / (n + 1 : ℝ)) * avg n) atTop (𝓝 (1 * a)) := by
    -- Proof comment: multiplying by an asymptotically unit factor preserves the limit.
    exact hratio.mul havg
  have hdiff :
      Tendsto
        (fun n : ℕ ↦ avg (n + 1) - ((n : ℝ) / (n + 1 : ℝ)) * avg n)
        atTop (𝓝 (a - 1 * a)) := by
    -- Proof comment: the normalized term is the difference of two asymptotically equal pieces.
    exact havg_succ.sub hscaled
  simpa [avg, Cesaro.normalized_term_eq_succ_average_sub_scaled_average, one_mul] using hdiff
