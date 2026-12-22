/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import ReasLib.Algebra.BigOperators.MultisetProducts

/-!
# Norms of multiset products

In a seminormed commutative ring with multiplicative norm and unit norm one, taking
the norm commutes with multiset products. Products of closed unit ball entries
stay in the ball, and the erasure sum also stays in the ball when the product vanishes
in a normed field.
-/

public section

namespace Multiset

/-- A multiset product of elements of the closed unit ball has norm at most one
in a seminormed commutative ring with unit norm one. -/
theorem norm_prod_le_one {R : Type*} [SeminormedCommRing R] [NormOneClass R] (s : Multiset R)
    (hs : ∀ w ∈ s, ‖w‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons v t ih =>
    have hv := hs v (Multiset.mem_cons_self v t)
    have ht : ∀ u ∈ t, ‖u‖ ≤ 1 := fun u hu => hs u (Multiset.mem_cons_of_mem hu)
    rw [Multiset.prod_cons]
    exact (norm_mul_le v t.prod).trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans (ih ht))

/-- When a multiset of closed unit ball entries in a normed field has product
zero, the erasure sum has norm at most one. At most one erasure contributes a
nonzero product, and that product lies in the closed unit ball. -/
theorem norm_sumEraseProd_le_one_of_prod_eq_zero {K : Type*} [NormedField K] (s : Multiset K)
    (hs : ∀ w ∈ s, ‖w‖ ≤ 1) (hp : s.prod = 0) : ‖sumEraseProd s‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp at hp
  | cons v t ih =>
    have hv := hs v (Multiset.mem_cons_self v t)
    have ht : ∀ u ∈ t, ‖u‖ ≤ 1 := fun u hu => hs u (Multiset.mem_cons_of_mem hu)
    rw [sumEraseProd_cons]
    rcases eq_or_ne t.prod 0 with ht0 | ht0
    · rw [ht0, zero_add, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans (ih ht ht0)
    · have hv0 : v = 0 := by
        rw [Multiset.prod_cons] at hp
        exact (mul_eq_zero.1 hp).resolve_right ht0
      rw [hv0, zero_mul, add_zero]
      exact norm_prod_le_one t ht

end Multiset
