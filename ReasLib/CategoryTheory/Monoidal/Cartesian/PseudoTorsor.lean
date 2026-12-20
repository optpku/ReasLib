/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Pseudo-torsors in a cartesian monoidal category

Let `G` be a group object acting on an object `X` on the left. The action is a
pseudo-torsor when the shear morphism `G × X ⟶ X × X`, given by
`(g, x) ↦ (g • x, x)`, is an isomorphism. Thus for a pair `(y, x)` there is a
unique `g` with `g • x = y`, interpreted on generalized elements.

An action is trivial in the sense of this module if it is equivariantly
isomorphic to the regular left action of `G` on itself by multiplication.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {G : C} [GrpObj G]

/-- A module object is a pseudo-torsor when its shear morphism
`(g, x) ↦ (g • x, x)` is an isomorphism. -/
class IsPseudoTorsor (X : Mod C G) : Prop where
  /-- The shear morphism of a pseudo-torsor is an isomorphism. -/
  isIso_leftSMul : IsIso (ModObj.leftSMul G X.X)

namespace IsPseudoTorsor

end IsPseudoTorsor

/-- A module object is trivial when it is equivariantly isomorphic to the regular left action. -/
abbrev IsTrivial (X : Mod C G) : Prop :=
  Nonempty (regular G ≅ X)

namespace IsTrivial

end IsTrivial

end CategoryTheory.Mod
