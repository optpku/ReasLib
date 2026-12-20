/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/GradedObject/Abelian.lean
-/

module

public import ReasLib.CategoryTheory.GradedObject.Instances

/-! # Pointwise operations on graded objects -/

@[expose] public section

open CategoryTheory Category Limits

namespace CategoryTheory.GradedObject

universe w v' u' v u

variable {β : Type w} {C : Type u} [Category.{v} C]

section ZeroMorphisms

variable [HasZeroMorphisms C]

/-- A graded object is zero iff it is so in each degree. -/
lemma isZero_iff (X : GradedObject β C) : IsZero X ↔ ∀ b, IsZero (X b) := by
  simp only [IsZero.iff_id_eq_zero]; exact ⟨fun h b ↦ congr($h b), funext⟩

end ZeroMorphisms

section Preadditive

variable [Preadditive C]

variable {X Y : GradedObject β C}

@[simp] lemma add_apply (f g : X ⟶ Y) (b : β) : (f + g) b = f b + g b := rfl

@[simp] lemma neg_apply (f : X ⟶ Y) (b : β) : (-f) b = -f b := rfl

@[simp] lemma sub_apply (f g : X ⟶ Y) (b : β) : (f - g) b = f b - g b := rfl

end Preadditive

end CategoryTheory.GradedObject
