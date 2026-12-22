/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Comparison
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.Naturality
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift
public import ReasLib.CategoryTheory.Sites.Sheafification.Map
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.Setoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Setoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.LocalProperties
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Restriction
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Over
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.FiberObject.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Points
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.LocalConditions
public import ReasLib.CategoryTheory.Sites.TypeSheafification
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Precomposition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor

/-!
# Canonical comparison of quotient stacks of a group action

This module constructs the 1-morphism `F_p : [X/_p G] ⟶ [[X/G]]` on the
prestack of the action groupoid and the selected stackification extension
`F : [X/G] ⟶ [[X/G]]`.
-/

@[expose] public section

-- Exposed maps use private pullback side conditions and constructor laws.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Limits Opposite
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.GroupAlgebraicSpace
open AlgebraicGeometry.GroupoidAlgebraicSpace
open CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj MonoidalLeftAction
open scoped Bicategory
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck

noncomputable section

universe u

namespace AlgebraicGeometry.QuotientStack.GroupAction

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

/-- The morphism `b = π ∘ x : U ⟶ B` associated to a scheme-valued point of `X`. -/
def pointBase (G : GroupAlgebraicSpace B) (X : Action G) {U : Over S}
    (x : ofOver U ⟶ X.X.left) : ofOver U ⟶ B :=
  x ≫ X.X.hom

end AlgebraicGeometry.QuotientStack.GroupAction
