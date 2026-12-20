/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Pullback

/-!
# Restriction of a groupoid scheme

This module constructs the restriction of a groupoid scheme along a morphism to its object
scheme, together with its canonical morphism to the original groupoid scheme.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The canonical map from the arrows of a restricted groupoid to the original arrows. -/
def pullbackArrow {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) : (G.toPreRelation.pullback g).left ⟶ G.R :=
  Limits.pullback.fst G.toPreRelation.hom (prod.map g g)

end AlgebraicGeometry.GroupoidScheme
