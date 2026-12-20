/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Functor.Hom

/-!
# Transporting a Hom bifunctor across pointwise equivalences

A family of types pointwise equivalent to the Hom-sets of a functor inherits the canonical
`Cᵒᵖ × C` action.  The construction uses mathlib's uncurried Hom-bifunctor convention and is
suited to quotient, colimit, and localization presentations of Hom-sets.
-/

@[expose] public section

universe uC vC uD vD uP

namespace CategoryTheory.Functor.HomBifunctor

open Opposite

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable (F : C ⥤ D)
variable (P : C → C → Type uP)
variable (e : ∀ X Y, P X Y ≃ (F.obj X ⟶ F.obj Y))

/-- The action on a presented Hom-set, transported from precomposition and postcomposition in
the target category. -/
noncomputable def ofEquivMap {p q : Cᵒᵖ × C} (f : p ⟶ q) :
    P p.1.unop p.2 ⟶ P q.1.unop q.2 :=
  ↾fun x ↦ (e q.1.unop q.2).symm
    (F.map f.1.unop ≫ e p.1.unop p.2 x ≫ F.map f.2)

section Comparison

variable (P : C → C → Type vD)
variable (e : ∀ X Y, P X Y ≃ (F.obj X ⟶ F.obj Y))

end Comparison

end CategoryTheory.Functor.HomBifunctor
