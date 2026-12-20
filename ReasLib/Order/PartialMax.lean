/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Order.Monotone.Basic

/-!
# Partial pointwise maxima

`partialMax g n` is the pointwise maximum of the functions `g 0` through `g n`.
These maxima increase pointwise with `n` and dominate each included function.
Where the full family of values is bounded above, its pointwise supremum
bounds every partial maximum.
-/

@[expose] public section

universe u

/-- The partial pointwise maxima of a sequence of real-valued functions. -/
def partialMax {α : Type u} (g : ℕ → α → ℝ) : ℕ → α → ℝ
  | 0 => g 0
  | n + 1 => fun x ↦ max (partialMax g n x) (g (n + 1) x)

/-- The zeroth partial maximum is the first function in the sequence. -/
theorem partialMax_zero {α : Type u} (g : ℕ → α → ℝ) :
    partialMax g 0 = g 0 := rfl

/-- The successor stage adjoins the next function by taking the pointwise maximum. -/
theorem partialMax_succ {α : Type u} (g : ℕ → α → ℝ) (n : ℕ) :
    partialMax g (n + 1) = fun x ↦ max (partialMax g n x) (g (n + 1) x) := rfl

/-- The partial maxima form a monotone real sequence at each point. -/
lemma partialMax_monotone {α : Type u} (g : ℕ → α → ℝ) (x : α) :
    Monotone (fun n ↦ partialMax g n x) := by
  refine monotone_nat_of_le_succ ?_
  intro n
  rw [partialMax_succ]
  exact le_max_left _ _

/-- The term at index `n` is bounded above by the partial maximum at index `n`. -/
lemma le_partialMax {α : Type u} (g : ℕ → α → ℝ) (x : α) :
    ∀ n, g n x ≤ partialMax g n x := by
  intro n
  induction n with
  | zero =>
      simp [partialMax_zero]
  | succ n ihn =>
      rw [partialMax_succ]
      exact le_max_right _ _

/-- At a point where the sequence is bounded above, every partial maximum is
bounded above by the supremum of the sequence at that point. -/
lemma partialMax_le_ciSup {α : Type u} (g : ℕ → α → ℝ) (x : α)
    (hbdd : BddAbove (Set.range (fun n ↦ g n x))) :
    ∀ n, partialMax g n x ≤ ⨆ m, g m x := by
  intro n
  induction n with
  | zero =>
      simpa [partialMax_zero] using le_ciSup hbdd 0
  | succ n ihn =>
      rw [partialMax_succ]
      exact max_le ihn (le_ciSup hbdd (n + 1))
