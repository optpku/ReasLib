/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group.BaseChange
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Slice pullback of actions of group algebraic spaces

Pulling a `G`-action back along `f : B' ⟶ B` yields a
`baseChange G f`-action, together with the comparison of iterated
group pullbacks and transport of actions along group isomorphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits
open CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj MonoidalLeftAction

noncomputable section

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace

/-- The action morphism of a slice-pulled module object. -/
def pullbackActionSmul {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupAlgebraicSpace B) (X : Action G) :
    (baseChange G f).X ⊗ (CategoryTheory.Over.pullback f).obj X.X ⟶ (CategoryTheory.Over.pullback f).obj X.X :=
  Functor.LaxMonoidal.μ (CategoryTheory.Over.pullback f) G.X X.X ≫ (CategoryTheory.Over.pullback f).map X.mod.smul

end AlgebraicGeometry.GroupAlgebraicSpace
