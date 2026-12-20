/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Invariant morphisms of a pre-relation

A morphism of algebraic spaces over a base is invariant under a pre-relation when it
equalizes the source and target projections.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

/-- A morphism `φ : U ⟶ X` of algebraic spaces over `B` is invariant under a pre-relation
`P` when it equalizes the source and target projections of `P`.

This is the morphism-level predicate (equalizing `P.t` and `P.s`). It is distinct from
`IsInvariant` on subobjects of `U`.
-/
def IsInvariantHom {S : Scheme.{u}} {B : AlgebraicSpace S} {U X : Over B}
    (P : PreRelation U) (φ : U ⟶ X) : Prop :=
  P.t ≫ φ = P.s ≫ φ

end AlgebraicGeometry.AlgebraicSpace.PreRelation
