/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism

/-!
# A scheme as an algebraic space over itself

The identity map presents the base as an algebraic space. Every scheme
over that base has a canonical map to this space.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The algebraic space represented by the identity over the base scheme. -/
abbrev overSelf (S : Scheme.{u}) : AlgebraicSpace S :=
  ofOver (Over.mk (𝟙 S))

/-- Expand the presentation of the base by its identity morphism. -/
theorem overSelf_eq (S : Scheme.{u}) :
    overSelf S = ofOver (Over.mk (𝟙 S)) := rfl

/-- Regard a scheme over `S` as an algebraic space over `overSelf S`. -/
def asOverSelf {S : Scheme.{u}} (T : Over S) : Over (overSelf S) :=
  Over.mk (ofOverMap (Over.homMk T.hom (Category.comp_id T.hom)))

/-- The underlying space of the structure map represents the given scheme. -/
theorem asOverSelf_left {S : Scheme.{u}} (T : Over S) :
    (asOverSelf T).left = ofOver T := rfl

end AlgebraicGeometry.AlgebraicSpace
