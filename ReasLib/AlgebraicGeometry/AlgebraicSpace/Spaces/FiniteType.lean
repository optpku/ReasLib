/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProper
public import ReasLib.CategoryTheory.Fibered.FullSubcategory.Stack
public import ReasLib.CategoryTheory.Fibered.Stack.Over.Projection

/-!
# The stack of finite-type algebraic spaces

The full subcategory of `Spaces` on pairs `X / U` whose structure morphism is of
finite type, its restricted projection, and its stack structure over the fppf site.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces

namespace FiniteType

/-- Package a finite-type morphism `X ⟶ ofOver U` as an object of the full
subcategory. -/
def mk {S : Scheme.{u}} {U : Over S} {X : AlgebraicSpace S}
    (pX : X ⟶ ofOver U) [FiniteType pX] :
    (Spaces.finiteType S).FullSubcategory where
  obj := Spaces.mk pX
  property := (inferInstance : FiniteType pX)

/-- Objects of the finite-type full subcategory have finite-type structure
morphisms. -/
instance instFiniteType {S : Scheme.{u}}
    (x : (Spaces.finiteType S).FullSubcategory) :
    FiniteType x.obj.hom :=
  x.property

/-- The inclusion of finite-type objects into `Spaces`. -/
abbrev inclusion (S : Scheme.{u}) :
    (Spaces.finiteType S).FullSubcategory ⥤ Spaces S :=
  (Spaces.finiteType S).ι

/-- The projection from finite-type algebraic spaces is the restriction of
`Spaces.p` to the finite-type full subcategory. -/
def p (S : Scheme.{u}) : (Spaces.finiteType S).FullSubcategory ⥤ Over S :=
  (Spaces.finiteType S).ι ⋙ (Spaces.p : Spaces S ⥤ Over S)

end FiniteType

end AlgebraicGeometry.AlgebraicSpace.Spaces
