/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.BirkhoffSum.Average

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Birkhoff averages of indicators

The Birkhoff average of the real-valued indicator of a set is its empirical
visit frequency along the orbit. The formula counts the times from zero up to
but excluding `n` at which the orbit belongs to the set and divides by `n`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open scoped BigOperators

/-- The Birkhoff average of the indicator of `s` under `τ` is the number of visits
to `s` at times less than `n`, divided by `n`. -/
lemma birkhoffAverage_indicator_eq_ncard_div {α : Type*} (τ : α → α)
    (s : Set α) (n : ℕ) (ω : α) :
    birkhoffAverage ℝ τ (Set.indicator s (fun _ ↦ (1 : ℝ))) n ω =
      ({k : ℕ | k < n ∧ (τ^[k]) ω ∈ s}.ncard : ℝ) / n := by
  classical
  -- Proof comment: rewrite the Birkhoff sum as a finite sum of `0`/`1` terms and identify it
  -- with the filtered-cardinality of the times whose orbit points lie in `s`.
  let times : Set ℕ := {k : ℕ | k < n ∧ (τ^[k]) ω ∈ s}
  let timesFin : times.Finite := (Set.finite_lt_nat n).subset fun _ hk ↦ hk.1
  have htimes :
      timesFin.toFinset =
        (Finset.range n).filter (fun k ↦ (τ^[k]) ω ∈ s) := by
    ext k
    simp [times]
  have hsum :
      ∑ k ∈ Finset.range n, Set.indicator s (fun _ ↦ (1 : ℝ)) ((τ^[k]) ω) =
        (times.ncard : ℝ) := by
    -- Proof comment: first identify the `0`/`1` sum with the filtered finset cardinality, then
    -- transport that cardinality to the finite set `times`.
    calc
      ∑ k ∈ Finset.range n, Set.indicator s (fun _ ↦ (1 : ℝ)) ((τ^[k]) ω) =
          (((Finset.range n).filter fun k ↦ (τ^[k]) ω ∈ s).card : ℝ) := by
            simpa only [Set.indicator_apply] using
              (Finset.sum_boole (fun k ↦ (τ^[k]) ω ∈ s) (Finset.range n) :
                (∑ x ∈ Finset.range n,
                    if (τ^[x]) ω ∈ s then (1 : ℝ) else 0) =
                  (((Finset.range n).filter fun k ↦ (τ^[k]) ω ∈ s).card : ℝ))
      _ = (times.ncard : ℝ) := by
            rw [Set.ncard_eq_toFinset_card times timesFin, htimes]
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul]
  calc
    (n : ℝ)⁻¹ *
        ∑ k ∈ Finset.range n, Set.indicator s (fun _ ↦ (1 : ℝ)) ((τ^[k]) ω) =
        (n : ℝ)⁻¹ * (times.ncard : ℝ) := by rw [hsum]
    _ = (times.ncard : ℝ) / n := by rw [div_eq_mul_inv, mul_comm]
    _ = ({k : ℕ | k < n ∧ (τ^[k]) ω ∈ s}.ncard : ℝ) / n := by simp [times]
