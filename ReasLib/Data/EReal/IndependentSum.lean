/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.EReal.FiniteSum
public import ReasLib.Data.EReal.Supremum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Supremum of a finite sum over independent choices

When each summand depends on its own coordinate of a finite tuple, the
supremum over all tuples is the sum of the separate suprema. Negation also
distributes over a finite sum of extended reals whose summands all avoid
`⊥`. These identities support the Fenchel conjugacy formula for finite
infimal convolutions.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16,
  for the conjugacy application.
-/

public section

/-- Negation commutes with a finite sum when all summands avoid negative infinity. -/
lemma EReal.neg_finset_sum {ι : Type*} (s : Finset ι) (b : ι → EReal)
    (hb : ∀ i ∈ s, b i ≠ ⊥) : -(s.sum b) = s.sum (fun i ↦ -b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, b j ≠ ⊥ := fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      EReal.neg_add (.inl (hb i (Finset.mem_insert_self ..))) (.inr (EReal.finset_sum_ne_bot s b hs)),
      sub_eq_add_neg, ih hs]

/-- The supremum over independent choices in a finite sum splits into a sum of suprema. -/
lemma EReal.iSup_fin_sum {X : Type*} {m : ℕ} (g : Fin m → X → EReal) :
    (⨆ u : Fin m → X, ∑ i, g i (u i)) = ∑ i, ⨆ x, g i x := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, ← ih, EReal.iSup_add_eq_iSup_prod]
    apply Equiv.iSup_congr (Fin.consEquiv (fun _ : Fin (m + 1) ↦ X)).symm
    intro x
    simp [Fin.sum_univ_succ, Fin.tail]
