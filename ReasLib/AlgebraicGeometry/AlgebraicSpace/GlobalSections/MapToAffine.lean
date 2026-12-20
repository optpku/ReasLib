/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections

/-! # Coefficient maps for morphisms to affine schemes -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {A : CommRingCat.{u}}

/-- Restricting a morphism to an affine scheme to the chosen atlas gives a scheme morphism. -/
def affineAtlasHom {a : Spec A ⟶ S} (f : X ⟶ ofOver (Over.mk a)) :
    (chosenPresentation X).U ⟶ Over.mk a :=
  Yoneda.fullyFaithful.preimage
    ((chosenPresentation X).atlas ≫ f :
      yoneda.obj (chosenPresentation X).U ⟶ yoneda.obj (Over.mk a))

end AlgebraicGeometry.AlgebraicSpace.Hom
