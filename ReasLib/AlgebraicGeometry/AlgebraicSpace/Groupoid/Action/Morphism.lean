/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action

/-!
# Morphisms of action groupoids of algebraic spaces

An equivariant morphism induces a morphism of action groupoids with arrow map `1_G × f`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

/-- The map on arrows induced by an equivariant morphism between group algebraic space
actions. -/
def ofActionArrow (G : GroupAlgebraicSpace B) {X Y : GroupAlgebraicSpace.Action G}
    (f : X ⟶ Y) : (ofAction G X).R ⟶ (ofAction G Y).R :=
  G.X ◁ f.hom

end AlgebraicGeometry.GroupoidAlgebraicSpace
