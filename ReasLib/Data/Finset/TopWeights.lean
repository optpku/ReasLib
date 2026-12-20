/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Maximizing weights at fixed cardinality

A finite set maximizes the sum of its real weights among sets of the same
cardinality exactly when each chosen weight is at least every omitted
weight. A single exchange gives the necessary condition. For sufficiency,
cancel the intersection of the two sets and compare the remaining weights
on their equal-cardinality differences.
-/

public section

/-- Fixed-cardinality weight maximization is equivalent to
every kept weight dominating every omitted weight. -/
lemma Finset.sum_maximal_iff_forall_le_of_notMem {ι : Type*} (w : ι → ℝ) (A : Finset ι) :
    (∀ B : Finset ι, B.card = A.card → ∑ e ∈ B, w e ≤ ∑ e ∈ A, w e) ↔
      ∀ a ∈ A, ∀ b ∉ A, w b ≤ w a := by
  classical
  constructor
  · -- Exchange one kept position with one omitted position.
    intro h a ha b hb
    have hb' : b ∉ A.erase a := fun hm ↦ hb (Finset.mem_of_mem_erase hm)
    have hc : (insert b (A.erase a)).card = A.card := by
      rw [Finset.card_insert_of_notMem hb', Finset.card_erase_add_one ha]
    have hw := h _ hc
    rw [Finset.sum_insert hb', ← Finset.sum_erase_add _ _ ha] at hw
    linarith
  · -- Cancel the intersection, then bound the two differences by a common weight.
    intro h B hB
    have hc : (B \ A).card = (A \ B).card := Finset.card_sdiff_comm hB
    have hdiff : ∑ e ∈ B \ A, w e ≤ ∑ e ∈ A \ B, w e := by
      by_cases hn : (A \ B).Nonempty
      · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (A \ B) w hn
        calc
          ∑ e ∈ B \ A, w e ≤ ∑ _e ∈ B \ A, w a :=
            Finset.sum_le_sum fun e he ↦ h a (Finset.mem_sdiff.mp ha).1 e (Finset.mem_sdiff.mp he).2
          _ = ∑ _e ∈ A \ B, w a := by simp only [Finset.sum_const, hc]
          _ ≤ ∑ e ∈ A \ B, w e := Finset.sum_le_sum hmin
      · have hA0 := Finset.not_nonempty_iff_eq_empty.mp hn
        have hBcard : (B \ A).card = 0 := by
          simpa only [hA0, Finset.card_empty] using hc
        have hB0 : B \ A = ∅ := Finset.card_eq_zero.mp hBcard
        simp only [hA0, hB0, Finset.sum_empty, le_refl]
    have hsplitA := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := B)) (f := w)
    have hsplitB := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := A) (s₂ := B)) (f := w)
    rw [Finset.sdiff_inter_self_left] at hsplitA
    rw [Finset.inter_comm A B, Finset.sdiff_inter_self_left, Finset.inter_comm B A] at hsplitB
    rw [← hsplitA, ← hsplitB]
    exact add_le_add hdiff le_rfl
