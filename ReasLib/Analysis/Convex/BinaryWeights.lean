/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Normalized binary weights

A finite family of real weights taking values zero or one and summing
to one has exactly one index of weight one. Such families arise by
choosing an index and assigning zero everywhere else. A sum of vectors
with these weights is the vector at the unique selected index.
-/

public section

open scoped BigOperators

variable {α : Type*} [Fintype α]

/-- A finite real weight family is binary and normalized if each weight is zero or one
and the weights sum to one. -/
@[expose] def IsBinaryWeights (lam : α → ℝ) : Prop :=
  (∑ a, lam a) = 1 ∧ ∀ a, lam a = 0 ∨ lam a = 1

/-- `IsBinaryWeights lam` unfolds to the convexity equation together with the `0`-`1`
restriction on every multiplier. -/
theorem isBinaryWeights_iff {lam : α → ℝ} :
    IsBinaryWeights lam ↔
      (∑ a, lam a) = 1 ∧ ∀ a, lam a = 0 ∨ lam a = 1 :=
  Iff.rfl

/-- The weight family equal to one at `a` and zero elsewhere is binary and normalized. -/
lemma isBinaryWeights_single [DecidableEq α] (a : α) :
    IsBinaryWeights (fun b ↦ if b = a then 1 else 0) := by
  constructor
  · -- Only the anchor index contributes to the total mass.
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb
      simp
    · intro ha
      exact False.elim (ha (by simp))
  · -- Every coefficient of the one-hot family is either `0` or `1`.
    intro b
    by_cases hb : b = a
    · right
      simp [hb]
    · left
      simp [hb]

/-- A normalized binary weight family has exactly one coefficient equal to one. -/
theorem IsBinaryWeights.existsUnique_eq_one {lam : α → ℝ}
    (hbin : IsBinaryWeights lam) :
    ∃! a, lam a = 1 := by
  classical
  rcases hbin with ⟨hsum, h01⟩
  -- First show that some coefficient must equal `1`, otherwise the total mass is `0`.
  have hexists : ∃ a, lam a = 1 := by
    by_contra hnot
    have hallZero : ∀ a, lam a = 0 := by
      intro a
      rcases h01 a with hzero | hone
      · exact hzero
      · exfalso
        exact hnot ⟨a, hone⟩
    have hsumZero : (∑ a, lam a) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro a ha
      exact hallZero a
    linarith
  rcases hexists with ⟨a, ha⟩
  -- Splitting off the active coefficient shows every other coefficient sums to `0`.
  have hsplit :
      (Finset.univ.erase a).sum lam + lam a = 1 := by
    calc
      (Finset.univ.erase a).sum lam + lam a = ∑ b, lam b := by
        exact Finset.univ.sum_erase_add lam (Finset.mem_univ a)
      _ = 1 := hsum
  have hsumEraseZero : (Finset.univ.erase a).sum lam = 0 := by
    linarith [ha, hsplit]
  have hzeroOff :
      ∀ b ∈ Finset.univ.erase a, lam b = 0 := by
    have hnonneg : ∀ b ∈ Finset.univ.erase a, 0 ≤ lam b := by
      intro b hb
      rcases h01 b with hzero | hone <;> linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsumEraseZero
  refine ⟨a, ha, ?_⟩
  intro b hb
  by_cases hba : b = a
  · exact hba
  · exfalso
    have hbZero : lam b = 0 := hzeroOff b (by simp [hba])
    linarith

/-- A finite weighted sum in a real module with normalized binary weights equals
one of the summands before weighting. -/
theorem IsBinaryWeights.exists_sum_smul_eq
    {β : Type*} [AddCommMonoid β] [Module ℝ β]
    (v : α → β) {lam : α → ℝ}
    (hbin : IsBinaryWeights lam) :
    ∃ a, (∑ b, lam b • v b) = v a := by
  classical
  rcases hbin with ⟨hsum, h01⟩
  rcases IsBinaryWeights.existsUnique_eq_one ⟨hsum, h01⟩ with ⟨a, ha, hunique⟩
  -- Any coefficient different from the active one must vanish.
  have hzeroOff : ∀ b, b ≠ a → lam b = 0 := by
    intro b hba
    rcases h01 b with hzero | hone
    · exact hzero
    · exfalso
      exact hba (hunique b hone)
  have hsumEraseZero : (Finset.univ.erase a).sum (fun b ↦ lam b • v b) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro b hb
    have hbZero : lam b = 0 := hzeroOff b (Finset.mem_erase.mp hb).1
    simp [hbZero]
  refine ⟨a, ?_⟩
  -- Splitting the sum at the active index collapses the weighted average to `v a`.
  calc
    ∑ b, lam b • v b = (Finset.univ.erase a).sum (fun b ↦ lam b • v b) + lam a • v a := by
      simpa using (Finset.univ.sum_erase_add (fun b ↦ lam b • v b) (by simp : a ∈ Finset.univ)).symm
    _ = 0 + lam a • v a := by rw [hsumEraseZero]
    _ = v a := by simp [ha]
