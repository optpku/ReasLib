/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Presentation

/-!
# Sheaves associated to algebraic spaces

This module records the presheaf and sheaf valued functors of points of an algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The forgetful functor sending an algebraic space to its functor of points. -/
def forgetToPresheaf {S : Scheme.{u}} :
    AlgebraicSpace S ⥤ ((Over S)ᵒᵖ ⥤ Type u) where
  obj X := X.functorOfPoints
  map f := f

/-- The underlying presheaf of `forgetToPresheaf.obj X` is the functor of points. -/
theorem forgetToPresheaf_obj {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (forgetToPresheaf.obj X) = X.functorOfPoints :=
  rfl

/-- The action of `forgetToPresheaf` on morphisms is the identity on transformations. -/
theorem forgetToPresheaf_map {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    forgetToPresheaf.map f = f :=
  rfl

end AlgebraicGeometry.AlgebraicSpace
