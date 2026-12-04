/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse-linear bounds from Lyapunov recurrences

A Lyapunov sequence that decreases by at least a positive multiple of an
antitone gap and dominates that gap at successor indices gives an
inverse-linear upper bound on the gap. The proof telescopes the decreases
and bounds the gap's prefix sum below by the number of terms times its
last term.

The same coefficient `p / (p + k + 1)` bounds a sequence relative to
its initial value when the one-step contraction factors are
`(p + n) / (p + n + 1)`.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 11 and 12.
-/

public section

/-- The sum of the terms `a 1, …, a (k + 1)` of an antitone real sequence is bounded below
by `(k + 1) * a (k + 1)`. -/
lemma antitonePrefixSumLowerBound
    {a : ℕ → ℝ}
    (hanti : Antitone a)
    (k : ℕ) :
    (k + 1 : ℝ) * a (k + 1) ≤
      Finset.sum (Finset.range (k + 1)) (fun n ↦ a (n + 1)) := by
  -- Each prefix term dominates the final term because the sequence is antitone.
  calc
    (k + 1 : ℝ) * a (k + 1)
      = Finset.sum (Finset.range (k + 1)) (fun _n ↦ a (k + 1)) := by
          simp
    _ ≤ Finset.sum (Finset.range (k + 1)) (fun n ↦ a (n + 1)) := by
          refine Finset.sum_le_sum ?_
          intro n hn
          exact hanti (Nat.succ_le_of_lt (Finset.mem_range.mp hn))

/-- For `p > 0`, if the Lyapunov sequence `Φ` decreases at each step by at least
`p⁻¹ * a n` and dominates the antitone gap sequence `a` at successor indices, then
`a (k + 1)` has the one-sided upper bound `(p / (p + k + 1)) * Φ 0`. -/
lemma sublinearBoundOfAntitoneGapLyapunovRecursion
    (p : ℝ)
    (Φ a : ℕ → ℝ)
    (hp : 0 < p)
    (hstep : ∀ n, Φ (n + 1) ≤ Φ n - p⁻¹ * a n)
    (hgap_le : ∀ n, a (n + 1) ≤ Φ (n + 1))
    (hanti : Antitone a)
    (k : ℕ) :
    a (k + 1) ≤ (p / (p + k + 1 : ℝ)) * Φ 0 := by
  have hp_inv_nonneg : 0 ≤ p⁻¹ := inv_nonneg.mpr hp.le
  have hstep' :
      ∀ n, p⁻¹ * a (n + 1) ≤ Φ n - Φ (n + 1) := by
    intro n
    have ha_mono : a (n + 1) ≤ a n := hanti (Nat.le_succ n)
    have hscaled :
        p⁻¹ * a (n + 1) ≤ p⁻¹ * a n := by
      exact mul_le_mul_of_nonneg_left ha_mono hp_inv_nonneg
    have hrec : p⁻¹ * a n ≤ Φ n - Φ (n + 1) := by
      linarith [hstep n]
    exact hscaled.trans hrec
  have hsum :
      p⁻¹ * Finset.sum (Finset.range (k + 1)) (fun n ↦ a (n + 1)) ≤
        Φ 0 - Φ (k + 1) := by
    -- Summing the one-step recursion telescopes the Lyapunov term.
    have htel := Finset.sum_range_sub Φ (k + 1)
    calc
      p⁻¹ * Finset.sum (Finset.range (k + 1)) (fun n ↦ a (n + 1)) =
          Finset.sum (Finset.range (k + 1)) (fun n ↦ p⁻¹ * a (n + 1)) := by
            rw [Finset.mul_sum]
      _ ≤ Finset.sum (Finset.range (k + 1)) (fun n ↦ Φ n - Φ (n + 1)) := by
            refine Finset.sum_le_sum ?_
            intro n hn
            exact hstep' n
      _ = Φ 0 - Φ (k + 1) := by
            calc
              Finset.sum (Finset.range (k + 1)) (fun n ↦ Φ n - Φ (n + 1)) =
                  Finset.sum (Finset.range (k + 1)) (fun n ↦ -(Φ (n + 1) - Φ n)) := by
                    refine Finset.sum_congr rfl ?_
                    intro n hn
                    ring
              _ = -Finset.sum (Finset.range (k + 1)) (fun n ↦ Φ (n + 1) - Φ n) := by
                    rw [Finset.sum_neg_distrib]
              _ = -(Φ (k + 1) - Φ 0) := by
                    rw [htel]
              _ = Φ 0 - Φ (k + 1) := by
                    ring
  have hprefix :
      p⁻¹ * ((k + 1 : ℝ) * a (k + 1)) ≤
        Φ 0 - Φ (k + 1) := by
    -- Antitonicity lets us replace the whole prefix sum by its final term.
    have hprefix_sum :=
      antitonePrefixSumLowerBound hanti k
    calc
      p⁻¹ * ((k + 1 : ℝ) * a (k + 1)) ≤
          p⁻¹ * Finset.sum (Finset.range (k + 1)) (fun n ↦ a (n + 1)) := by
            exact mul_le_mul_of_nonneg_left hprefix_sum hp_inv_nonneg
      _ ≤ Φ 0 - Φ (k + 1) := hsum
  have haux :
      ((1 : ℝ) + (k + 1 : ℝ) / p) * a (k + 1) ≤ Φ 0 := by
    -- Combine the prefix estimate with `a (k + 1) ≤ Φ (k + 1)`.
    have hprefix' :
        ((k + 1 : ℝ) / p) * a (k + 1) ≤ Φ 0 - Φ (k + 1) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hprefix
    nlinarith [hprefix', hgap_le k]
  have hcoeff :
      ((p + k + 1 : ℝ) / p) * a (k + 1) ≤ Φ 0 := by
    -- Rewrite the coefficient into the single denominator used in the statement.
    have hcoeff_eq :
        ((p + k + 1 : ℝ) / p) * a (k + 1) =
          ((1 : ℝ) + (k + 1 : ℝ) / p) * a (k + 1) := by
      field_simp [hp.ne']
      ring
    rw [hcoeff_eq]
    exact haux
  have hfactor :
      a (k + 1) =
        (p / (p + k + 1 : ℝ)) * (((p + k + 1 : ℝ) / p) * a (k + 1)) := by
    field_simp [hp.ne', show (p + k + 1 : ℝ) ≠ 0 by positivity]
  -- Multiply the coefficient bound by the positive reciprocal denominator.
  calc
    a (k + 1) =
        (p / (p + k + 1 : ℝ)) * (((p + k + 1 : ℝ) / p) * a (k + 1)) := hfactor
    _ ≤ (p / (p + k + 1 : ℝ)) * Φ 0 := by
        exact mul_le_mul_of_nonneg_left hcoeff (by positivity)
