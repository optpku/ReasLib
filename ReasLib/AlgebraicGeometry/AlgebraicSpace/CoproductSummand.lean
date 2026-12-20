/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison

/-!
# Algebraic spaces from sheaf coproduct summands

This module constructs an algebraic space from a sheaf summand of a coproduct
identified with the functor of points of an algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

/-- The inclusion `F i ⟶ X` of a sheaf coproduct summand, namely the cofan inclusion followed by
the inverse of the comparison isomorphism `X ≅ ∐ F`. -/
def sheafCoprodSummandInclusion
    {S : Scheme.{u}} {X : AlgebraicSpace S} {I : Type v}
    {F : I → Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {c : Cofan F} (e : X.functorOfPoints ≅ c.pt.obj) (i : I) :
    (F i).obj ⟶ X.functorOfPoints :=
  (c.inj i).hom ≫ e.inv

end AlgebraicGeometry.AlgebraicSpace
