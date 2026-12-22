/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
Source: https://github.com/wl-ma/MatDecompFormal
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card
import ReasLib.Order.LeastElement

/-!
# Head-Tail Decomposition

This file constructs the canonical head-tail splitting of a nonempty finite
linear order `α`.  The *head* element is the minimum of `α`; the *tail* is the
subtype of elements strictly above the minimum. The main output is a strictly monotone
equivalence

  `headTailLexEquiv : α ≃ Unit ⊕ₗ { a : α // a ≠ headElem }`

used throughout the descent drivers to peel off the leading index at each
induction step.

## Main definitions

* `TailIdx`: the indices other than the minimum.
* `headElem`: the minimum element of `α`.
* `headTailEquiv`: equivalence `α ≃ Unit ⊕ { a // a ≠ headElem }`.
* `headTailLexEquiv`: order-preserving variant using the lexicographic sum `⊕ₗ`.
* `sumToLexEquiv`: canonical equivalence `β ⊕ γ ≃ β ⊕ₗ γ`.

## Main statements

* `headTailLexEquiv_strictMono`: `headTailLexEquiv` is strictly monotone.
* `headTail_card_lt`: the tail has strictly smaller cardinality than `α`.

The inverse of `sumToLexEquiv` has simp rules for both the lexicographic
constructors and the ordinary constructors viewed in the lexicographic sum.
Mathlib's `Sum.Lex.toLex_strictMono` gives strict monotonicity of this conversion
from the plain sum order to the lexicographic order.
-/

namespace MatDecompFormal.Framework

section HeadTail

variable {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]

/-- The minimum element of `α`, taken over the full `Finset.univ`. -/
noncomputable def headElem : α := Finset.min' Finset.univ Finset.univ_nonempty

/-- The tail of a nonempty finite linear order, obtained by deleting its least element. -/
abbrev TailIdx (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] :=
  { i : ι // i ≠ headElem (α := ι) }

/-- Every element of `α` is at least `headElem`. -/
lemma headElem_le (a : α) : headElem (α := α) ≤ a := by
  classical
  exact Finset.min'_le _ a (by simp)

/-- The singleton subtype `{ a : α // a = headElem }` is equivalent to `Unit`. -/
noncomputable def headSubtypeEquivUnit :
    { a : α // a = headElem (α := α) } ≃ Unit :=
  Equiv.subtypeEqUnit (headElem (α := α))

/-- The singleton equivalence sends every representative of the minimum to `()`. -/
@[simp] theorem headSubtypeEquivUnit_apply
    (x : { a : α // a = headElem (α := α) }) :
    headSubtypeEquivUnit (α := α) x = () := rfl

/-- The inverse singleton equivalence returns the minimum with its equality proof. -/
@[simp] theorem headSubtypeEquivUnit_symm_apply :
    (headSubtypeEquivUnit (α := α)).symm () = ⟨headElem (α := α), rfl⟩ := rfl

/-- The singleton subtype `{ a : α // a = headElem }` is order-isomorphic to `Unit`. -/
noncomputable def headSubtypeOrderIsoUnit :
    { a : α // a = headElem (α := α) } ≃o Unit where
  toEquiv := headSubtypeEquivUnit (α := α)
  map_rel_iff' := by
    intro x y
    simp

/-- Split `α` into its head element and the remaining tail:
`α ≃ Unit ⊕ { a : α // a ≠ headElem }`. -/
noncomputable def headTailEquiv :
    α ≃ Unit ⊕ TailIdx α :=
  Equiv.sumComplUnit (headElem (α := α))

/-- Removing the minimum from a nonempty finite linear order strictly decreases its cardinality. -/
theorem headTail_card_lt [Fintype (TailIdx α)] :
    Fintype.card (TailIdx α) < Fintype.card α :=
  Fintype.card_subtype_lt (x := headElem (α := α)) (by simp)

/-- The plain head-tail split sends the minimum to the left summand. -/
@[simp] theorem headTailEquiv_apply_head :
    headTailEquiv (α := α) (headElem (α := α)) = Sum.inl () := by
  apply (headTailEquiv (α := α)).symm.injective
  rw [Equiv.symm_apply_apply]
  rfl

/-- The plain head-tail split sends an element of the tail to the right summand. -/
@[simp] theorem headTailEquiv_apply_tail
    (x : TailIdx α) :
    headTailEquiv (α := α) x = Sum.inr x := by
  simp [headTailEquiv]

/-- The inverse plain head-tail split sends the left summand to the minimum. -/
@[simp] theorem headTailEquiv_symm_apply_inl :
    (headTailEquiv (α := α)).symm (Sum.inl ()) = headElem (α := α) := by
  change ↑((headSubtypeEquivUnit (α := α)).symm ()) = headElem (α := α)
  rfl

/-- The inverse plain head-tail split sends the right summand to its underlying element. -/
@[simp] theorem headTailEquiv_symm_apply_inr
    (x : TailIdx α) :
    (headTailEquiv (α := α)).symm (Sum.inr x) = x := by
  simp [headTailEquiv]

/-- The canonical equivalence between the plain sum `β ⊕ γ` and the
lexicographic sum `β ⊕ₗ γ`, sending `inl`/`inr` to `inlₗ`/`inrₗ`. -/
noncomputable def sumToLexEquiv (β γ : Type*) : β ⊕ γ ≃ β ⊕ₗ γ := toLex

/-- The inverse sum equivalence sends the lexicographic left constructor to `Sum.inl`. -/
@[simp] theorem sumToLexEquiv_symm_apply_inl {β γ : Type*} (x : β) :
    (sumToLexEquiv β γ).symm (Sum.inlₗ x) = Sum.inl x := rfl

/-- The inverse sum equivalence sends the lexicographic right constructor to `Sum.inr`. -/
@[simp] theorem sumToLexEquiv_symm_apply_inr {β γ : Type*} (x : γ) :
    (sumToLexEquiv β γ).symm (Sum.inrₗ x) = Sum.inr x := rfl

/-- The inverse sum equivalence sends `Sum.inl` viewed in the lexicographic sum to `Sum.inl`. -/
@[simp] theorem sumToLexEquiv_symm_apply_inl_raw {β γ : Type*} (x : β) :
    (sumToLexEquiv β γ).symm (Sum.inl x : β ⊕ₗ γ) = Sum.inl x := rfl

/-- The inverse sum equivalence sends `Sum.inr` viewed in the lexicographic sum to `Sum.inr`. -/
@[simp] theorem sumToLexEquiv_symm_apply_inr_raw {β γ : Type*} (x : γ) :
    (sumToLexEquiv β γ).symm (Sum.inr x : β ⊕ₗ γ) = Sum.inr x := rfl

/-- The order-strict head-tail splitting:
`α ≃ Unit ⊕ₗ { a : α // a ≠ headElem }`,
where `Unit` carries the head (minimum) element and the right summand carries
the tail, ordered lexicographically. -/
noncomputable def headTailLexEquiv :
    α ≃ Unit ⊕ₗ TailIdx α :=
  (headTailEquiv (α := α)).trans (sumToLexEquiv Unit (TailIdx α))

/-- The lexicographic head-tail split sends the minimum to the left summand. -/
@[simp] theorem headTailLexEquiv_apply_head :
    headTailLexEquiv (α := α) (headElem (α := α)) = Sum.inlₗ () := by
  simp [headTailLexEquiv, sumToLexEquiv]

/-- The lexicographic head-tail split sends an element of the tail to the right summand. -/
@[simp] theorem headTailLexEquiv_apply_tail
    (x : TailIdx α) :
    headTailLexEquiv (α := α) x = Sum.inrₗ x := by
  simp [headTailLexEquiv, sumToLexEquiv]

/-- The inverse lexicographic head-tail split sends the left summand to the minimum. -/
@[simp] theorem headTailLexEquiv_symm_apply_inl :
    (headTailLexEquiv (α := α)).symm (Sum.inlₗ ()) = headElem (α := α) := by
  rfl

/-- The inverse lexicographic head-tail split sends the right summand to its underlying element. -/
@[simp] theorem headTailLexEquiv_symm_apply_inr
    (x : TailIdx α) :
    (headTailLexEquiv (α := α)).symm (Sum.inrₗ x) = x := by
  rfl

/-- `headTailLexEquiv` is strictly monotone: it respects the linear order of `α`
and the lexicographic order of `Unit ⊕ₗ { a // a ≠ headElem }`. -/
lemma headTailLexEquiv_strictMono : StrictMono (headTailLexEquiv (α := α)) :=
  (OrderIso.sumComplUnit (headElem (α := α)) headElem_le).strictMono

end HeadTail

end MatDecompFormal.Framework
