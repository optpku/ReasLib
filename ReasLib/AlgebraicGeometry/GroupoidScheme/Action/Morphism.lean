/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Action

/-!
# Morphisms of action groupoids

This module constructs the morphism of action groupoids induced by an equivariant morphism.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The map on arrows induced by an equivariant morphism between group-scheme actions. -/
def ofActionArrow {S : Scheme.{u}} (G : Grp (Over S))
    {X Y : GroupScheme.Action G} (f : Y ⟶ X) :
    (ofAction G Y).R ⟶ (ofAction G X).R :=
  G.X ◁ f.hom

end AlgebraicGeometry.GroupoidScheme
