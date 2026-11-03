/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Functorial
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FirstOrder

/-!
# Compatible local deformations of maps of algebraic spaces

Given first-order thickenings `X ⊂ X'` and `Y ⊂ Y'` over `B`, a map
`a : X ⟶ Y`, and an `𝒪_X`-linear comparison of conormal sheaves, each object
`U'` of `X'_spaces,étale` is assigned the set of maps `U'.left ⟶ Y'` over `B`
that restrict to `a` on `X ×_{X'} U'` and induce the given conormal comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

variable {S : Scheme.{u}} {B X X' Y Y' : AlgebraicSpace S}

/-- Restrict a candidate local deformation along a morphism of spaces-étale objects. -/
def restrictHom {U' V' : spacesEtaleSite X'} (f : V' ⟶ U') (a' : U'.left ⟶ Y') :
    V'.left ⟶ Y' :=
  f.left ≫ a'

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
