/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Pro.Presentation

/-!
# Morphisms to constant pro-objects

For a functor `F : A ⥤ Pro B`, the sets of morphisms from `F.obj a` to the constant
pro-object on `L : B` form a bifunctor, contravariant in `a` and covariant in `L`.
For any pro-object `X`, morphisms from `X` to the constant pro-object on `L` are
equivalent to the value at `L` of the functor `B ⥤ Type` realizing `X`.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped CategoryTheory

noncomputable section

universe uA vA uB vB uC vC

namespace CategoryTheory.Pro

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]

/-- The bifunctor of morphisms from a `Pro B`-valued functor to constant pro-objects. -/
noncomputable def representedHom (F : A ⥤ Pro B) : Aᵒᵖ × B ⥤ Type vB :=
  (F.op.prod (Pro.yoneda : B ⥤ Pro B)) ⋙ Functor.hom (Pro B)

/-- The Yoneda realization of a pro-object, evaluated on a constant pro-object. -/
noncomputable def homYonedaEquiv (X : Pro B) (L : B) :
    (X ⟶ Pro.yoneda.obj L) ≃ ((Pro.inclusion B).obj X).unop.obj L :=
  (inclusion.fullyFaithful.homEquiv).trans <|
    (opEquiv _ _).trans <|
      (Iso.homCongr (Coyoneda.opIso.app (Opposite.op L)) (Iso.refl _)).trans coyonedaEquiv

variable {C : Type uC} [Category.{vC} C]

end CategoryTheory.Pro
