/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Smooth
public import ReasLib.CategoryTheory.Subobject.Invariant

/-!
# Locally closed subspaces of an algebraic space groupoid's object space

For an algebraic space groupoid over `B` with object space `U`, a locally closed
subspace `Z ⊂ U` becomes an object of `Over B` by composing its inclusion with
the structure map `U ⟶ B`. The inclusion then defines a morphism to the
groupoid's object space in `Over B`. This module records the underlying spaces
and maps of these constructions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- The locally closed subspace `Z ⊂ U` viewed as an object of `Over B` with structure map
`Z.ι ≫ G.U.hom`. -/
def overObj {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    (Z : LocallyClosedSubspace G.U.left) : Over B :=
  Over.mk (Z.ι ≫ G.U.hom)

/-- The structure morphism of `overObj G Z` is `Z.ι ≫ G.U.hom`. -/
theorem overObj_hom {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (Z : LocallyClosedSubspace G.U.left) :
    (overObj G Z).hom = Z.ι ≫ G.U.hom :=
  rfl

/-- The underlying algebraic space of `overObj G Z` is `Z.X`. -/
theorem overObj_left {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (Z : LocallyClosedSubspace G.U.left) :
    (overObj G Z).left = Z.X :=
  rfl

/-- The inclusion `Z ⊂ U` as a morphism of objects over `B`. -/
def overι {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    (Z : LocallyClosedSubspace G.U.left) : overObj G Z ⟶ G.U :=
  Over.homMk Z.ι rfl

/-- The underlying morphism of algebraic spaces of `overι G Z` is `Z.ι`. -/
theorem overι_left {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (Z : LocallyClosedSubspace G.U.left) :
    (overι G Z).left = Z.ι :=
  rfl

end AlgebraicGeometry.GroupoidAlgebraicSpace
