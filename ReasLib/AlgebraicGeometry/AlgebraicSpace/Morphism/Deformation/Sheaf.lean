/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Sections

/-!
# The sheaf of compatible local deformations of maps

Given first-order thickenings `X ⊂ X'` and `Y ⊂ Y'` over `B`, a map
`a : X ⟶ Y`, and an `𝒪_X`-linear comparison of conormal sheaves, the
compatible local lifts of `a` assemble into a sheaf of sets on
`X'_spaces,étale`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

variable {S : Scheme.{u}} {B X X' Y Y' : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
