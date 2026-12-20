/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation

/-!
# The stabilizer diagram of a groupoid in algebraic spaces

This module constructs the canonical diagram comparing pairs of arrows in a
groupoid in algebraic spaces with the fibres of its stabilizer.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- The source fibre `R ×_{s, U} U` of a groupoid in algebraic spaces. -/
def sourceFiber {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    Over B :=
  pullback G.s (𝟙 G.U)

/-- The first projection from the source fibre to the arrow space. -/
def sourceUnitInverse {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) : G.sourceFiber ⟶ G.R :=
  pullback.fst G.s (𝟙 G.U)

/-- The projection from the source fibre to the object space. -/
def sourceProjection {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) : G.sourceFiber ⟶ G.U :=
  pullback.snd G.s (𝟙 G.U)

end AlgebraicGeometry.GroupoidAlgebraicSpace
