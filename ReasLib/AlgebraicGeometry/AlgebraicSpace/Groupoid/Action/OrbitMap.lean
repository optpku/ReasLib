/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Saturation

/-!
# Orbit maps of group algebraic space actions

Orbit maps describe the action on a family of points and compare its sheaf
surjectivity with the saturation map of the restricted action groupoid.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open GroupoidAlgebraicSpace
open scoped CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace.Action

/-- The orbit map `(g, x') ↦ a(g, φ(x'))` associated to a morphism `φ : X' ⟶ X`
over `B`. -/
def orbitMap {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)
    (X : Action G) {X' : Over B} (φ : X' ⟶ X.X) : G.X ⊗ X' ⟶ X.X :=
  (G.X ◁ φ) ≫ actionTarget G X

end AlgebraicGeometry.GroupAlgebraicSpace.Action
