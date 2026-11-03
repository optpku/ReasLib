/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace.LocallyClosed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Smooth
public import ReasLib.CategoryTheory.Subobject.Invariant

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
