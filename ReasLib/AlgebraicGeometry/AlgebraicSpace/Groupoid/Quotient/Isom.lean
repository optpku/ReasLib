/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Product
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.Setoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Setoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Over
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.FiberObject.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Points
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Sites.Sheafification.Map
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.LocalConditions
public import ReasLib.CategoryTheory.Sites.TypeSheafification
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Precomposition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeFunctor

/-!
# Representing object of Isom on a quotient stack

This module constructs the algebraic space `S' ×_{(y', x')} R` representing morphisms in
`[U/_p R]` between two scheme-valued points of `U`, together with its relative sheaf of
points on `(Sch/S')_fppf` with restrictions given by precomposition.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- A `T`-section of the relative points of `isomPullback G x' y'` over `S'`. -/
def isomPullbackSection {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {S' : Over S} (x' y' : ofOver S' ⟶ G.U.left)
    (T : (Over S')ᵒᵖ) : Type (u + 1) :=
  { r : ofOver T.unop.left ⟶ G.R.left //
    r ≫ G.t.left = ofOverMap T.unop.hom ≫ y' ∧
      r ≫ G.s.left = ofOverMap T.unop.hom ≫ x' }

end AlgebraicGeometry.GroupoidAlgebraicSpace
