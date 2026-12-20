/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: ReasLib, Shangtong Zhang
-/

module

public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Finite sums over consecutive intervals

A finite sum over a half-open interval can be regrouped along monotone natural-number boundaries.
-/

open Finset

/-- Summing over consecutive half-open blocks with monotone boundaries gives the sum over
the full half-open interval, including when some blocks are empty. -/
public lemma Finset.sum_Ico_sum_Ico {α : Type*}
  [AddCommMonoid α] {n m : ℕ} (hnm : n ≤ m)
  (f : ℕ → α) {t : ℕ → ℕ} (ht : Monotone t) :
  ∑ k ∈ Ico n m, ∑ i ∈ Ico (t k) (t (k + 1)), f i =
    ∑ i ∈ Ico (t n) (t m), f i := by
  refine Nat.le_induction ?base ?succ m hnm
  simp
  intro m hnm ih
  rw [←Ico_union_Ico_eq_Ico (b := m), sum_union, ih]
  simp
  nth_rw 3 [←Ico_union_Ico_eq_Ico (b := t m)]
  rw [sum_union]
  apply Ico_disjoint_Ico_consecutive
  apply ht hnm
  apply ht (Nat.le_succ m)
  apply Ico_disjoint_Ico_consecutive
  exact hnm
  simp
