/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid

/-!
# Scheme-valued points of a groupoid in algebraic spaces

This module constructs the contravariant groupoid-valued functor of scheme-valued
points of a groupoid in algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite AlgebraicSpace

noncomputable section

universe u

set_option maxHeartbeats 1000000 in
section

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- A morphism between two scheme-valued points of a groupoid in algebraic spaces. -/
structure SpacePointHom {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T : Over S} (x y : ofOver T ⟶ G.U.left) where
  /-- The underlying scheme-valued arrow. -/
  arrow : ofOver T ⟶ G.R.left
  /-- The arrow has source `x`. -/
  source : arrow ≫ G.s.left = x
  /-- The arrow has target `y`. -/
  target : arrow ≫ G.t.left = y

namespace SpacePointHom

/-- Construct a morphism of scheme-valued points from an arrow with specified endpoints. -/
def ofArrow {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {T : Over S} {x y : ofOver T ⟶ G.U.left} (arrow : ofOver T ⟶ G.R.left)
    (source : arrow ≫ G.s.left = x) (target : arrow ≫ G.t.left = y) :
    G.SpacePointHom x y :=
  ⟨arrow, source, target⟩

end SpacePointHom

end AlgebraicGeometry.GroupoidAlgebraicSpace

end
