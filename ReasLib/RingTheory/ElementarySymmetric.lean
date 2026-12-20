/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Terence Tao
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import ReasLib.Algebra.BigOperators.MultisetProducts
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Data.Multiset.Powerset

/-!
# Elementary symmetric functions of multisets

The elementary symmetric sum of a multiset with an added element splits
according to whether the corresponding submultiset uses that occurrence.
-/

namespace Multiset

variable {R : Type*} [CommSemiring R]

/-- The degree-`k + 1` elementary symmetric sum after adding an occurrence of `a` is
the old degree-`k + 1` sum plus `a` times the old degree-`k` sum. -/
public theorem esymm_cons_succ (a : R) (t : Multiset R) (k : ℕ) :
    (a ::ₘ t).esymm (k + 1) = t.esymm (k + 1) + a * t.esymm k := by
  simp only [esymm, powersetCard_cons, map_add, sum_add, map_map, Function.comp_def,
    prod_cons, sum_map_mul_left]

/-- For a nonempty multiset `t`, the degree-`t.card` elementary symmetric sum of
`a ::ₘ t` equals the product of `t` plus `a` times its degree-`t.card - 1` sum. -/
public theorem esymm_card_cons (a : R) (t : Multiset R) (ht : t ≠ 0) :
    (a ::ₘ t).esymm t.card = t.prod + a * t.esymm (t.card - 1) := by
  have hcard : t.card - 1 + 1 = t.card := Nat.sub_add_cancel (card_pos.mpr ht)
  have h := esymm_cons_succ a t (t.card - 1)
  rw [hcard] at h
  have htop : t.esymm t.card = t.prod := by
    simp [esymm, powersetCard_self]
  rw [h, htop]

/-- In a nonempty multiset, the sum of the products obtained by omitting one
occurrence is the elementary symmetric sum of degree one less than the cardinality.
The two sums satisfy the same cons recurrence. -/
public theorem sumEraseProd_eq_esymm (s : Multiset R) (hs : s ≠ 0) :
    sumEraseProd s = s.esymm (s.card - 1) := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons v t ih =>
    simp only [sumEraseProd_cons, card_cons, Nat.add_sub_cancel]
    rcases eq_or_ne t 0 with rfl | ht
    · simp [Multiset.esymm]
    · rw [ih ht, esymm_card_cons v t ht]

end Multiset
