/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.CategoricalQuotient
public import ReasLib.CategoryTheory.Limits.Shapes.Cofork.BaseChange

/-!
# Invariant base change of groupoids in algebraic spaces

An invariant morphism from the object space to an algebraic space gives a groupoid
over that space. Its base change, regarded over the original base, has a
pre-relation canonically isomorphic to the invariant base-changed pre-relation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

open AlgebraicSpace

/-- The object space of `G`, regarded over `X` along an invariant morphism `φ`. -/
def overU {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) : Over X.left :=
  Over.mk φ.left

end AlgebraicGeometry.GroupoidAlgebraicSpace
