/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Suprema over nonempty finsets

The indexed supremum over the subtype of a nonempty finset equals its `sup'`.
For a real-valued family a nonnegative value in the finset also lets the nested
supremum over membership be computed by `sup'`.
-/

public section

/-- The supremum indexed by the subtype of a nonempty finset is its finite supremum. -/
lemma iSup_subtype_eq_sup' {A β : Type*} [ConditionallyCompleteLattice β]
    {T : Finset A} (hT : T.Nonempty) (f : A → β) :
    ⨆ (t : T), f t = T.sup' hT f := by
  have hrange : Set.range (fun t : T => f t) = f '' (T : Set A) := by
    ext y
    constructor
    · rintro ⟨⟨t, ht⟩, rfl⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  rw [iSup, hrange, ← Finset.sup'_eq_csSup_image T hT f]

/-- For a nonempty finset of indices with at least one nonnegative real value, the
nested supremum over membership equals `sup'`. The witness absorbs the value
`sSup ∅ = 0` from indices outside the finset. -/
lemma biSup_eq_sup'_of_finset {A : Type*} {T : Finset A} (hT : T.Nonempty) (f : A → ℝ)
    (h_nonneg : ∃ t ∈ T, 0 ≤ f t) :
    ⨆ t ∈ T, f t = T.sup' hT f := by
  have h_sSup : sSup (∅ : Set ℝ) = 0 := Real.sSup_empty
  have h_cond : ∃ x ∈ T, sSup ∅ ≤ f x := by
    obtain ⟨t, ht, hft⟩ := h_nonneg
    exact ⟨t, ht, h_sSup ▸ hft⟩
  have h_image_ne : (T.image f).Nonempty := hT.image f
  have h := Finset.ciSup_eq_max'_image f h_cond h_image_ne
  rw [h, Finset.max'_eq_sup', Finset.sup'_image]
  simp only [Function.comp_def, id]
