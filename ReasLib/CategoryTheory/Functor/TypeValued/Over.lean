/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Functor.TypeValuedFlat

/-!
# Explicit over-category model for a type-valued functor

This module supplies the computational form of Mathlib's equivalence between
the elements of a fiber functor and an over-category in a category of
elements.  It is a low-level companion for calculations of colimits indexed
by that equivalence.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace CategoryTheory.FunctorToTypes.FromOverFunctor

variable {C : Type u} [Category.{v} C]

open Functor.Elements in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit equivalence from the category of elements of the fiber of a
type-valued functor at `x` to the over-category of `x` in its category of
elements.  Unlike the opaque Mathlib owner, this companion is available for
definitional calculations of indexing diagrams. -/
def elementsEquivalence
    (F : C ⥤ Type w) {X : C} (x : F.obj X) :
    (FunctorToTypes.fromOverFunctor F x).Elements ≌ Over (F.elementsMk X x) where
  functor.obj u :=
    Over.mk (homMk (x := F.elementsMk u.obj.left u.val.1) u.obj.hom
      ((FunctorToTypes.mem_fromOverSubfunctor_iff (F := F) (x := x)
        (U := u.obj) u.val.1).1 u.val.2))
  functor.map f :=
    Over.homMk (homMk f.hom.left (Subtype.ext_iff.1 f.map_val))
  inverse.obj u :=
    Functor.elementsMk _ (Over.mk u.hom.1) ⟨u.left.val,
      (FunctorToTypes.mem_fromOverSubfunctor_iff (F := F) (x := x)
        (U := Over.mk u.hom.1) u.left.val).2 u.hom.2⟩
  inverse.map f := homMk (Over.homMk f.left.hom (congr_arg Hom.hom (Over.w f)))
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := by simp_all; rfl

end CategoryTheory.FunctorToTypes.FromOverFunctor
