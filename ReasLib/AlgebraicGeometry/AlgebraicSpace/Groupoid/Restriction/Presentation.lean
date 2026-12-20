/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Fibre-product presentation of restricted groupoid arrows

The restricted arrows identify with the iterated source and target fibre products.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- The arrow space in the iterated fibre-product presentation of a restriction. -/
abbrev iteratedPullbackArrows {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {U' : Over B} (g : U' ⟶ G.U) : Over B :=
  Limits.pullback (Limits.pullback.fst G.s g) (Limits.pullback.snd g G.t)

end AlgebraicGeometry.GroupoidAlgebraicSpace
