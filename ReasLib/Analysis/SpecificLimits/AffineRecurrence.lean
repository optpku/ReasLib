/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds for affine recurrences on invariant sets

For a self-map of an invariant set, the inequality
`F x ≤ p * F (step x) + g x` with `p ≥ 0` can be iterated along a
finite orbit. The resulting bound is the sum of a weighted terminal value
and the forcing terms weighted by successive powers of `p`.

When `p < 1`, `F` is bounded above, and `g ≤ e`, taking a supremum
gives the bound `F ≤ e / (1 - p)` on the invariant set.
-/

public section

open scoped BigOperators

namespace AffineRecurrence

/-- On a nonempty invariant set, a bounded scalar recurrence with multiplier
`0 ≤ p < 1` and forcing bounded above by `e` is bounded above by `e / (1 - p)`. -/
theorem le_of_bounded {α : Type*} {K : Set α} {F g : α → ℝ} {step : α → α}
    {p e : ℝ} (hp : 0 ≤ p) (hp_lt : p < 1) (hstep : Set.MapsTo step K K)
    (hbounded : BddAbove (F '' K)) (hK : K.Nonempty)
    (hrec : ∀ x ∈ K, F x ≤ p * F (step x) + g x)
    (hg : ∀ x ∈ K, g x ≤ e) :
    ∀ x ∈ K, F x ≤ e / (1 - p) := by
  have hsuccessor (x : α) (hx : x ∈ K) : F (step x) ≤ sSup (F '' K) :=
    le_csSup hbounded ⟨step x, hstep hx, rfl⟩
  have hsup : sSup (F '' K) ≤ p * sSup (F '' K) + e := by
    apply csSup_le (hK.image F)
    rintro _ ⟨x, hx, rfl⟩
    exact (hrec x hx).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hsuccessor x hx) hp) (hg x hx))
  have hsup_bound : sSup (F '' K) ≤ e / (1 - p) := by
    apply (le_div_iff₀ (sub_pos.mpr hp_lt)).mpr
    nlinarith only [hsup]
  intro x hx
  exact (le_csSup hbounded ⟨x, hx, rfl⟩).trans hsup_bound

/-- Along a finite orbit in an invariant set, a scalar recurrence with a
nonnegative multiplier is bounded by its weighted terminal value and the
weighted sum of the forcing along the orbit. -/
theorem le_iterate {α : Type*} {K : Set α} {F g : α → ℝ} {step : α → α} {p : ℝ}
    (hp : 0 ≤ p) (hstep : Set.MapsTo step K K)
    (hrec : ∀ x ∈ K, F x ≤ p * F (step x) + g x)
    (n : ℕ) {x : α} (hx : x ∈ K) :
    F x ≤ p ^ n * F (step^[n] x) +
      ∑ j ∈ Finset.range n, p ^ j * g (step^[j] x) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hnext := hrec _ (hstep.iterate n hx)
      calc
        F x ≤ p ^ n * F (step^[n] x) +
            ∑ j ∈ Finset.range n, p ^ j * g (step^[j] x) := ih
        _ ≤ p ^ n * (p * F (step (step^[n] x)) + g (step^[n] x)) +
            ∑ j ∈ Finset.range n, p ^ j * g (step^[j] x) := by
          exact add_le_add_left
            (mul_le_mul_of_nonneg_left hnext (pow_nonneg hp _)) _
        _ = p ^ (n + 1) * F (step^[n + 1] x) +
            ∑ j ∈ Finset.range (n + 1), p ^ j * g (step^[j] x) := by
          rw [Finset.sum_range_succ, Function.iterate_succ_apply', pow_succ]
          ring_nf

end AffineRecurrence
