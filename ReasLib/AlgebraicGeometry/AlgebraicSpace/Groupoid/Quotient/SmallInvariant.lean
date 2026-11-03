/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.PreRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Invariant
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Small
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.LocallyOfFinitePresentation

/-!
# Invariant morphisms out of a groupoid in algebraic spaces

A morphism from the object space of a groupoid in algebraic spaces to an
algebraic space is `R`-invariant when it equalizes source and target. The
atlas composite recovers such a morphism from a map out of the quotient stack.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- A morphism `φ : U ⟶ Y` of algebraic spaces over `S` is `R`-invariant for a
groupoid `G` in algebraic spaces when it equalizes the source and target maps
of `G`. -/
def IsInvariantHom {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {Y : AlgebraicSpace S}
    (φ : G.U.left ⟶ Y) : Prop :=
  G.t.left ≫ φ = G.s.left ≫ φ

end AlgebraicGeometry.GroupoidAlgebraicSpace
