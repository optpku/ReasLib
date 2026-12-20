/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Order.Sum.Order

/-!
# Splitting off a least element

A type with decidable equality splits into a chosen point and its complement.
When that point is least in a partial order, the split is an order isomorphism
with the lexicographic sum whose left summand is `Unit`.
-/

@[expose] public section

namespace Equiv

variable {α : Type*}

/-- The subtype of elements equal to `a` is equivalent to `Unit`. -/
def subtypeEqUnit (a : α) : {x : α // x = a} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨a, rfl⟩
  left_inv := by
    rintro ⟨x, rfl⟩
    rfl
  right_inv := by
    rintro ⟨⟩
    rfl

variable [DecidableEq α]

/-- Split a type at `a`, with `Unit` for the chosen point and its complement on the right. -/
def sumComplUnit (a : α) : α ≃ Unit ⊕ {x : α // x ≠ a} :=
  (Equiv.sumCompl fun x : α => x = a).symm.trans
    (Equiv.sumCongr (subtypeEqUnit a) (Equiv.refl _))

/-- The split at `a` sends `a` to the left summand. -/
@[simp] theorem sumComplUnit_apply_self (a : α) : sumComplUnit a a = Sum.inl () := by
  apply (sumComplUnit a).symm.injective
  rw [Equiv.symm_apply_apply]
  rfl

/-- The split at `a` sends an element of the complement to the right summand. -/
@[simp] theorem sumComplUnit_apply_of_ne (a : α) (x : {x : α // x ≠ a}) :
    sumComplUnit a x = Sum.inr x := by
  simp [sumComplUnit]

/-- The inverse of the split at `a` sends the left summand to `a`. -/
@[simp] theorem sumComplUnit_symm_apply_inl (a : α) :
    (sumComplUnit a).symm (Sum.inl ()) = a := rfl

/-- The inverse of the split at `a` sends the right summand to its underlying element. -/
@[simp] theorem sumComplUnit_symm_apply_inr (a : α) (x : {x : α // x ≠ a}) :
    (sumComplUnit a).symm (Sum.inr x) = x := rfl

end Equiv

namespace OrderIso

variable {α : Type*} [PartialOrder α] [DecidableEq α]

/-- Splitting a partial order at a least element `a` gives a lexicographic sum of `Unit`
and the subtype of all other elements. -/
def sumComplUnit (a : α) (ha : ∀ x : α, a ≤ x) : α ≃o Unit ⊕ₗ {x : α // x ≠ a} where
  toEquiv := (Equiv.sumComplUnit a).trans toLex
  map_rel_iff' := by
    let e : α ≃ Unit ⊕ₗ {x : α // x ≠ a} := (Equiv.sumComplUnit a).trans toLex
    intro x y
    change e x ≤ e y ↔ x ≤ y
    suffices h : ∀ u v, u ≤ v ↔ e.symm u ≤ e.symm v by
      simpa only [Equiv.symm_apply_apply] using h (e x) (e y)
    intro u v
    rcases u with (u | u) <;> rcases v with (v | v)
    · cases u
      cases v
      exact iff_of_true (Sum.Lex.inl_le_inl_iff.mpr le_rfl) le_rfl
    · exact iff_of_true (Sum.Lex.inl_le_inr u v) (ha v)
    · exact iff_of_false Sum.Lex.not_inr_le_inl
        (fun h ↦ u.property (le_antisymm h (ha u)))
    · exact Sum.Lex.inr_le_inr_iff

end OrderIso
