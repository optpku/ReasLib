/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xuran Sun, Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Sums over off-diagonal pairs

Swapping the coordinates of every ordered pair of distinct elements of a
finset preserves the sum of a function over those pairs. For a symmetric
real-valued function on a linearly ordered finset, the full off-diagonal sum
is twice the sum over strictly increasing pairs.

For a finite real vector, summing products of coordinates over ordered
distinct indices gives the square of the sum minus the sum of the squares.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 10.6. The swap and increasing-pair identities are used in the
  ReasBook formalization of the maximum-cut problem on a complete graph.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 4. The identity
  for products of coordinates is used in the ReasBook formalization of this
  section.
-/

public section

namespace Finset

/-- Swapping coordinates preserves the sum over ordered pairs of distinct elements of a finset. -/
theorem sum_offDiag_swap {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → α → M) :
    ∑ p ∈ s.offDiag, f p.2 p.1 = ∑ p ∈ s.offDiag, f p.1 p.2 := by
  refine Finset.sum_equiv (Equiv.prodComm α α) ?_ ?_
  · intro p
    simp only [Finset.mem_offDiag, Equiv.prodComm_apply]
    tauto
  · intro p hp
    rfl

/-- For a symmetric real kernel on a linearly ordered finset, the sum over distinct ordered pairs
is twice the sum over pairs with increasing coordinates. -/
theorem sum_offDiag_eq_two_mul_sum_filter_lt {α : Type*} [LinearOrder α]
    (s : Finset α) (f : α → α → ℝ) (hsymm : ∀ i j, f i j = f j i) :
    ∑ p ∈ s.offDiag, f p.1 p.2 =
      2 * ∑ p ∈ s.offDiag with p.1 < p.2, f p.1 p.2 := by
  have hsplit : s.offDiag =
      (s.offDiag.filter fun p ↦ p.1 < p.2) ∪ (s.offDiag.filter fun p ↦ p.2 < p.1) := by
    ext p
    simp only [mem_union, mem_filter]
    exact ⟨fun hp ↦ (lt_or_gt_of_ne (mem_offDiag.mp hp).2.2).imp
      (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩), fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (s.offDiag.filter fun p ↦ p.1 < p.2)
      (s.offDiag.filter fun p ↦ p.2 < p.1) :=
    disjoint_left.mpr fun _ hp hq ↦ lt_asymm (mem_filter.mp hp).2 (mem_filter.mp hq).2
  have hswap :
      ∑ p ∈ s.offDiag with p.2 < p.1, f p.1 p.2 =
        ∑ p ∈ s.offDiag with p.1 < p.2, f p.1 p.2 := by
    refine Finset.sum_equiv (Equiv.prodComm α α) ?_ ?_
    · intro p
      simp only [mem_filter, mem_offDiag, Equiv.prodComm_apply]
      tauto
    · intro p hp
      exact hsymm _ _
  conv_lhs => rw [hsplit, sum_union hdisj, hswap]
  ring

end Finset

open scoped BigOperators

/-- The sum of the products `u i * u j` over ordered distinct pairs equals the
square of the coordinate sum minus the sum of the coordinate squares. -/
lemma sum_erase_mul_sum_eq_sum_sq_sub_sum_sq {n : Nat} (u : Fin n → Real) :
    (∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j => u i * u j))) =
      (Finset.univ.sum u) ^ 2 - Finset.univ.sum (fun i => (u i) ^ 2) := by
  apply eq_sub_iff_add_eq.mpr
  rw [pow_two (Finset.univ.sum u), Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => by
    rw [pow_two]
    exact Finset.sum_erase_add _ _ hi
