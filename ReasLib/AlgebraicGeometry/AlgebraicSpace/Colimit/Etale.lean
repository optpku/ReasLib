/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.CartesianSystem

/-!
# An étale-local colimit criterion for algebraic spaces

A cocone of algebraic spaces over `B` is a colimit as soon as the spaces-étale
base-change functor to cartesian systems is an equivalence and affine étale
mapping-out holds for affine schemes over affine étale base changes of `B`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

variable {J : Type v} [Category.{v} J] {S : Scheme.{u}} {B : AlgebraicSpace S}
variable {D : J ⥤ Over B}

/-- The composite `U ⟶ X ×_B B' ⟶ X` of a test object over a base change of the apex. -/
def testToApex (c : Cocone D) {B' : AlgebraicSpace S} (π : B' ⟶ B)
    {U : AlgebraicSpace S} (u : U ⟶ overPullbackObj π c.pt) : U ⟶ c.pt.left :=
  u ≫ overPullbackFst π c.pt

/-- The composite `U ⟶ X ×_B B' ⟶ B'` of a test object over a base change of the apex. -/
def testToBase (c : Cocone D) {B' : AlgebraicSpace S} (π : B' ⟶ B)
    {U : AlgebraicSpace S} (u : U ⟶ overPullbackObj π c.pt) : U ⟶ B' :=
  u ≫ overPullbackSnd π c.pt

end AlgebraicGeometry.AlgebraicSpace
