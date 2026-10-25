/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.EReal.Operations

@[expose] public section

open scoped BigOperators

universe u v

noncomputable section

/-- Coercing a finite real sum to the extended reals equals the sum of the coerced terms. -/
lemma ereal_coe_sum {κ : Type*} (s : Finset κ) (φ : κ → ℝ) :
    (((∑ i ∈ s, φ i : ℝ) : EReal)) = ∑ i ∈ s, ((φ i : ℝ) : EReal) := by
  classical
  -- Induct over the finite set and push the coercion through one inserted term at a time.
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha hs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, hs]

/-- A finite sum of extended-real values is strictly below top whenever every summand is strictly below top. -/
lemma ereal_sum_lt_top {κ : Type*} (s : Finset κ) (φ : κ → EReal)
    (hφ : ∀ i ∈ s, φ i < ⊤) :
    (∑ i ∈ s, φ i) < ⊤ := by
  classical
  revert hφ
  refine Finset.induction_on s ?_ ?_
  · intro hφ
    simp
  · intro a s ha hs hφ
    have ha_top : φ a < ⊤ := hφ a (by simp)
    have hs_top : (∑ i ∈ s, φ i) < ⊤ := hs (fun i hi ↦ hφ i (by simp [hi]))
    -- Adding one more finite head term keeps the finite sum finite.
    rw [Finset.sum_insert ha]
    exact EReal.add_lt_top (lt_top_iff_ne_top.mp ha_top) (lt_top_iff_ne_top.mp hs_top)

