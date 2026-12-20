/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Finite bounds for extended-real-valued families

A family has a real upper bound exactly when its pointwise negation has a
real lower bound. The supremum of its range is `⊤` exactly when there is
no real upper bound. Dually, its indexed infimum is `⊥` exactly when there
is no real lower bound.
-/

public section

namespace EReal

/-- An extended-real-valued function admits a finite real upper bound. -/
def HasRealUpperBound {α : Type*} (f : α → EReal) : Prop :=
  ∃ c : ℝ, ∀ x, f x ≤ (c : EReal)

/-- A finite real upper bound is equivalent to a finite real lower bound for the negative. -/
lemma hasRealUpperBound_iff_neg_hasRealLowerBound
    {α : Type*} (f : α → EReal) :
    HasRealUpperBound f ↔ (∃ c : ℝ, ∀ x, (c : EReal) ≤ -f x) := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨-M, ?_⟩
    intro x
    -- Negating the upper-bound inequality gives the required lower bound on `-f`.
    have hx : f x ≤ (M : EReal) := hM x
    simpa using (EReal.neg_le_neg_iff.2 hx)
  · rintro ⟨M, hM⟩
    refine ⟨-M, ?_⟩
    intro x
    -- Reversing the same sign change recovers the original upper bound.
    have hx : -(-((M : ℝ) : EReal)) ≤ -f x := by
      simpa using hM x
    simpa using (EReal.neg_le_neg_iff.1 hx)

/-- The supremum of a slice is `⊤` exactly when the slice has no
real upper bound. -/
lemma sSup_range_eq_top_iff_no_realUpperBound
    {α : Type*} (f : α → EReal) :
    sSup (Set.range f) = (⊤ : EReal) ↔ ¬ HasRealUpperBound f := by
  constructor
  · intro hTop hUpper
    rcases hUpper with ⟨M, hM⟩
    have hsSup_le : sSup (Set.range f) ≤ (M : EReal) := by
      -- Any real upper bound on the slice dominates its supremum.
      rw [sSup_le_iff]
      intro y hy
      rcases hy with ⟨x, rfl⟩
      exact hM x
    have : (⊤ : EReal) ≤ (M : EReal) := by
      simpa [hTop] using hsSup_le
    simp at this
  · intro hNoUpper
    rw [EReal.eq_top_iff_forall_lt]
    intro M
    by_contra hM
    have hsSup_le : sSup (Set.range f) ≤ (M : EReal) := le_of_not_gt hM
    have hUpper : HasRealUpperBound f := by
      refine ⟨M, ?_⟩
      intro x
      -- Each slice value lies below the supremum, hence below the chosen real bound.
      exact
        le_trans (le_sSup (show f x ∈ Set.range f by exact ⟨x, rfl⟩)) hsSup_le
    exact hNoUpper hUpper

/-- An infimum is negative infinity exactly when there is no finite real lower bound. -/
theorem iInf_eq_bot_iff_no_realLowerBound {α : Sort*} (f : α → EReal) :
    iInf f = ⊥ ↔ ¬ ∃ c : ℝ, ∀ x, (c : EReal) ≤ f x := by
  constructor
  · rintro h ⟨c, hc⟩
    have hle := le_iInf hc
    rw [h] at hle
    exact (EReal.coe_ne_bot c) (le_antisymm hle bot_le)
  · intro h
    by_contra hne
    obtain ⟨c, _, hc⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr hne)
    exact h ⟨c, fun x => hc.le.trans (iInf_le _ x)⟩

end EReal
