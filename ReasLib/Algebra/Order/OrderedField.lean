/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Bounds.Defs

/-!
# Explicit ordered-field axioms

The axioms of an ordered field expressed through a strict total order and its compatibility with
addition and multiplication, together with the equivalence with Mathlib's `IsStrictOrderedRing`.
-/

@[expose] public section OrderedFieldAxioms

universe u

/-- The explicit ordered-field axioms: a strict total order compatible on the right with addition
and closed under multiplication of positive elements. -/
public structure OrderedFieldAxioms (F : Type u) [Field F] [LT F] : Prop where
  order : IsStrictTotalOrder F (· < ·)
  add_lt_add : ∀ {x y z : F}, x < y → x + z < y + z
  mul_pos : ∀ {x y : F}, 0 < x → 0 < y → 0 < x * y

/-- Construct ordered-field axioms from a strict total order, its compatibility with addition, and
positivity of multiplication. -/
public def OrderedFieldAxioms.of {F : Type u} [Field F] [LT F]
    (order : IsStrictTotalOrder F (· < ·))
    (add_lt_add : ∀ {x y z : F}, x < y → x + z < y + z)
    (mul_pos : ∀ {x y : F}, 0 < x → 0 < y → 0 < x * y) :
    OrderedFieldAxioms (F := F) :=
  ⟨order, add_lt_add, mul_pos⟩

variable (F : Type u)

/-- A strictly ordered ring that is a field satisfies the explicit ordered-field axioms. -/
public lemma orderedFieldAxioms_of_isStrictOrderedRing [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] : OrderedFieldAxioms (F := F) := by
  refine ⟨?order, ?add_lt_add, ?mul_pos⟩
  · infer_instance
  · intro x y z hxy
    simpa [add_comm] using add_lt_add_right hxy z
  · intro x y hx hy
    exact mul_pos hx hy

/-- The explicit ordered-field axioms are equivalent to `IsStrictOrderedRing`. -/
public theorem orderedField_iff_isStrictOrderedRing [Field F] [LinearOrder F] :
    OrderedFieldAxioms (F := F) ↔ IsStrictOrderedRing F := by
  constructor
  · intro h
    have add_le_add_left : ∀ a b : F, a ≤ b → ∀ c, a + c ≤ b + c := by
      intro a b hab c
      rcases lt_or_eq_of_le hab with hlt | hEq
      · exact (h.add_lt_add (z := c) hlt).le
      · simp [hEq]
    -- Local instance justification (proof-local temporary data): IsOrderedAddMonoid is constructed from the explicit OrderedFieldAxioms add_lt_add and is the `[IsOrderedAddMonoid R]` premise of `IsStrictOrderedRing.of_mul_pos`; keep it local.
    letI : IsOrderedAddMonoid F :=
      { add_le_add_left := add_le_add_left
        add_le_add_right := by
          intro a b hab c
          simpa [add_comm] using (add_le_add_left a b hab c) }
    have hzero_lt_one : (0 : F) < 1 := by
      rcases lt_trichotomy (0 : F) (1 : F) with hlt | hEq | hgt
      · exact hlt
      · exact (False.elim (one_ne_zero hEq.symm))
      · have hneg : (0 : F) < (-1 : F) := by
          have h' := h.add_lt_add (x := 1) (y := 0) (z := -1) hgt
          simpa using h'
        have hpos : (0 : F) < (-1 : F) * (-1 : F) := h.mul_pos hneg hneg
        simpa using hpos
    -- Local instance justification (proof-local temporary data): ZeroLEOneClass derives from hzero_lt_one and is the `[ZeroLEOneClass R]` premise of `IsStrictOrderedRing.of_mul_pos`; keep it local.
    letI : ZeroLEOneClass F := ⟨hzero_lt_one.le⟩
    refine IsStrictOrderedRing.of_mul_pos (R := F) (mul_pos := ?_)
    intro a b ha hb
    exact h.mul_pos ha hb
  · intro h
    exact orderedFieldAxioms_of_isStrictOrderedRing (F := F)

/-- In a strictly ordered field in which every nonempty set with an upper bound has a least upper
bound, every nonempty set with a lower bound has a greatest lower bound. -/
public theorem infimum_exists_of_bddBelow {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F]
    (lub : ∀ {E : Set F}, E.Nonempty → BddAbove E → ∃ b₀, IsLUB E b₀)
    {A : Set F} (hA : A.Nonempty) (hB : BddBelow A) :
    ∃ infA, IsGLB A infA := by
  classical
  rcases hA with ⟨a₀, ha₀⟩
  let B : Set F := (fun x : F => -x) '' A
  have hB_nonempty : B.Nonempty := ⟨-a₀, ⟨a₀, ha₀, rfl⟩⟩
  rcases hB with ⟨b₀, hb₀⟩
  have hB_bddAbove : BddAbove B := by
    refine ⟨-b₀, ?_⟩
    intro y hy
    rcases hy with ⟨x, hxA, rfl⟩
    have hb_le : b₀ ≤ x := hb₀ hxA
    have hneg : -x ≤ -b₀ := neg_le_neg hb_le
    simpa using hneg
  obtain ⟨c, hc⟩ := lub (E := B) hB_nonempty hB_bddAbove
  refine ⟨-c, ?_⟩
  constructor
  · intro x hxA
    have hxB : -x ∈ B := ⟨x, hxA, rfl⟩
    have hxc : -x ≤ c := hc.1 hxB
    have hneg : -c ≤ x := by
      have := neg_le_neg hxc
      simpa [neg_neg] using this
    exact hneg
  · intro b hbLower
    have hb_upper : -b ∈ upperBounds B := by
      intro y hy
      rcases hy with ⟨x, hxA, rfl⟩
      have hbx : b ≤ x := hbLower hxA
      have hneg : -x ≤ -b := neg_le_neg hbx
      simpa using hneg
    have hcle : c ≤ -b := hc.2 hb_upper
    have hneg : b ≤ -c := by
      have := neg_le_neg hcle
      simpa [neg_neg] using this
    exact hneg

/-- If `0 < x < y` in a strictly ordered field, then `1 / y` is positive and less than
`1 / x`. -/
public theorem one_div_pos_and_lt_one_div_of_lt {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {x y : F} (hx : 0 < x) (hxy : x < y) :
    0 < 1 / y ∧ 1 / y < 1 / x :=
  ⟨one_div_pos.mpr (hx.trans hxy), one_div_lt_one_div_of_lt hx hxy⟩

/-- If `a + t * b ≤ 0` for every positive `t` in an ordered field, then `a ≤ 0`. -/
public theorem le_zero_of_forall_pos_add_mul_le_zero {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {a b : F} (h : ∀ t > 0, a + t * b ≤ 0) : a ≤ 0 := by
  by_contra! ha
  obtain ⟨t, ht, hsmall⟩ := exists_pos_mul_lt ha |b|
  have habs : |t * b| < a := by
    simpa only [abs_mul, abs_of_pos ht, mul_comm t |b|] using hsmall
  have hpos : 0 < a + t * b := by
    simpa only [neg_add_cancel, add_comm (t * b) a] using
      add_lt_add_left (abs_lt.mp habs).1 a
  exact (not_lt_of_ge (h t ht)) hpos

end OrderedFieldAxioms
