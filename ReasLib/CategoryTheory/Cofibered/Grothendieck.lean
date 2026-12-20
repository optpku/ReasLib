/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
public import ReasLib.CategoryTheory.Cofibered.InGroupoids

/-!
# Grothendieck and discrete realizations of covariant functors

A groupoid-valued functor `C ⥤ Grpd` realizes as a category cofibered in groupoids via the
Grothendieck construction. A set-valued functor `C ⥤ Type` realizes as a category cofibered in
sets via the category of elements, and this embedding is fully faithful.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Opposite
open scoped Bicategory BasedFunctor

variable {C : Type u} [Category.{v} C]

/-- The Grothendieck projection associated to a groupoid-valued functor. -/
abbrev Functor.groupoidCopresheafProjection (F : C ⥤ Grpd.{vS, w}) :
    Grothendieck (F ⋙ Grpd.forgetToCat) ⥤ C :=
  Grothendieck.forget (F ⋙ Grpd.forgetToCat)

/-- An object of the Grothendieck construction is a pair `(U, x)` with `x` in `F(U)`. -/
def Functor.ofGroupoidValued.mkObj (F : C ⥤ Grpd.{vS, w}) (U : C) (x : F.obj U) :
    Grothendieck (F ⋙ Grpd.forgetToCat) :=
  ⟨U, x⟩

/-- A morphism `(U, x) ⟶ (V, y)` in the Grothendieck construction is a pair `(f, a)` with
`f : U ⟶ V` and `a : F(f)(x) ⟶ y` in `F(V)`. -/
def Functor.ofGroupoidValued.mkHom (F : C ⥤ Grpd.{vS, w})
    {U V : C} {x : F.obj U} {y : F.obj V}
    (f : U ⟶ V) (a : ((F ⋙ Grpd.forgetToCat).map f).toFunctor.obj x ⟶ y) :
    Functor.ofGroupoidValued.mkObj F U x ⟶ Functor.ofGroupoidValued.mkObj F V y where
  base := f
  fiber := a

end CategoryTheory
