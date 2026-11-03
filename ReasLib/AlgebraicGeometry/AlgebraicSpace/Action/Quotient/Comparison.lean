/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Precomposition
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Cartesian
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Atlas
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.Quotient.Category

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
open AlgebraicGeometry.QuotientStack.GroupAction
open CartesianMonoidalCategory MonoidalCategory
open Functor.IsFibered.InGroupoids.Stackification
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
