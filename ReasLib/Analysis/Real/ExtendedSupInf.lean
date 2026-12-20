/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.CompleteField
public import Mathlib.Data.EReal.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Suprema and infima in the extended reals

The extended supremum and infimum of a set of reals are taken after embedding
the set in `EReal`. The empty set has supremum `⊥` and infimum `⊤`.
Unboundedness above gives supremum `⊤`, and unboundedness below gives
infimum `⊥`. The module also shows that the embedding preserves finite sums
of real terms.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 1.2.
* Amir Beck, *First-Order Methods in Optimization*, Chapter 4.
-/

@[expose] public section ExtendedReals

/-- The extended supremum of a set of reals, computed in `EReal`. -/
public noncomputable def extendedSup (A : Set ℝ) : EReal :=
  sSup (Set.image (fun x : ℝ => (x : EReal)) A)

/-- The extended supremum of the empty set is `⊥`. -/
public lemma extendedSup_empty : extendedSup (∅ : Set ℝ) = (⊥ : EReal) := by
  simp [extendedSup]

/-- If a set of reals is not bounded above, its extended supremum is `⊤`. -/
public lemma extendedSup_not_bddAbove {A : Set ℝ} (hA : ¬ BddAbove A) :
    extendedSup A = (⊤ : EReal) := by
  classical
  have h_unbounded : ∀ n : ℕ, ∃ x ∈ A, (n : ℝ) < x := by
    have h := not_bddAbove_iff.1 hA
    intro n
    rcases h (n : ℝ) with ⟨x, hxA, hx⟩
    exact ⟨x, hxA, hx⟩
  have h_nat_le : ∀ n : ℕ, (n : EReal) ≤ extendedSup A := by
    intro n
    obtain ⟨x, hxA, hxgt⟩ := h_unbounded n
    have htop : BddAbove (Set.image (fun x : ℝ => (x : EReal)) A) :=
      ⟨⊤, by intro y hy; exact le_top⟩
    have hxle : (x : EReal) ≤ extendedSup A := by
      have hxmem : (x : EReal) ∈ Set.image (fun x : ℝ => (x : EReal)) A :=
        ⟨x, hxA, rfl⟩
      simpa [extendedSup] using le_csSup htop hxmem
    exact (EReal.coe_le_coe_iff.mpr (le_of_lt hxgt)).trans hxle
  by_contra hne
  have hlt : extendedSup A < (⊤ : EReal) := lt_top_iff_ne_top.mpr hne
  obtain ⟨r, hSup_lt, hr_lt_top⟩ := (EReal.lt_iff_exists_real_btwn).1 hlt
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hchain : extendedSup A < extendedSup A :=
    lt_of_lt_of_le (lt_trans hSup_lt (by exact_mod_cast hn)) (h_nat_le n)
  exact lt_irrefl _ hchain

/-- The extended infimum of a set of reals, computed in `EReal`. -/
public noncomputable def extendedInf (A : Set ℝ) : EReal :=
  sInf (Set.image (fun x : ℝ => (x : EReal)) A)

/-- The extended infimum of the empty set is `⊤`. -/
public lemma extendedInf_empty : extendedInf (∅ : Set ℝ) = (⊤ : EReal) := by
  simp [extendedInf]

/-- If a set of reals is not bounded below, its extended infimum is `⊥`. -/
public lemma extendedInf_not_bddBelow {A : Set ℝ} (hA : ¬ BddBelow A) :
    extendedInf A = (⊥ : EReal) := by
  classical
  have h_unbounded : ∀ n : ℕ, ∃ x ∈ A, x < -(n : ℝ) := by
    have h := not_bddBelow_iff.1 hA
    intro n
    rcases h (-(n : ℝ)) with ⟨x, hxA, hx⟩
    exact ⟨x, hxA, hx⟩
  have h_lt : ∀ n : ℕ, extendedInf A < ((-n : ℝ) : EReal) := by
    intro n
    obtain ⟨x, hxA, hxlt⟩ := h_unbounded n
    have hbot : BddBelow (Set.image (fun x : ℝ => (x : EReal)) A) :=
      ⟨⊥, by intro y hy; exact bot_le⟩
    have hle : extendedInf A ≤ (x : EReal) := by
      have hxmem : (x : EReal) ∈ Set.image (fun x : ℝ => (x : EReal)) A :=
        ⟨x, hxA, rfl⟩
      simpa [extendedInf] using csInf_le hbot hxmem
    exact lt_of_le_of_lt hle (by exact_mod_cast hxlt)
  by_contra hne
  have hbot_lt : (⊥ : EReal) < extendedInf A :=
    lt_of_le_of_ne bot_le (Ne.symm hne)
  obtain ⟨r, hr_bot, hr⟩ := (EReal.lt_iff_exists_real_btwn).1 hbot_lt
  obtain ⟨n, hn⟩ := exists_nat_gt (-r)
  have hneg : ((-n : ℝ) : EReal) < (r : EReal) := by
    have hn' : -(n : ℝ) < r := by
      simpa [neg_neg] using (neg_lt_neg hn)
    exact_mod_cast hn'
  have hchain : (r : EReal) < (r : EReal) :=
    lt_trans (lt_trans hr (h_lt n)) hneg
  exact lt_irrefl _ hchain

/-- Coercing a finite sum of real numbers into EReal equals the sum of the coerced real terms. -/
public lemma ereal_coe_finset_sum {α : Type*} (s : Finset α) (φ : α → ℝ) :
    ((s.sum φ : ℝ) : EReal) = s.sum (fun i ↦ ((φ i : ℝ) : EReal)) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha hs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, hs]

end ExtendedReals
