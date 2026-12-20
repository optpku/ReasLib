/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GlobalSections.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase

/-!
# Absolute spectrum morphisms of algebraic spaces

The canonical morphism to the spectrum of global sections and the morphisms
between affine algebraic spaces induced by ring maps, all viewed over `Spec ℤ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The morphism `Spec R' ⟶ Spec R` of algebraic spaces over `Spec ℤ` induced
by a ring map `R ⟶ R'`. -/
def specMapSpecZ {R R' : CommRingCat.{u}} (φ : R ⟶ R') :
    ofOver (overSpecZ (Spec R')) ⟶ ofOver (overSpecZ (Spec R)) :=
  ofOverMap (Over.homMk (Spec.map φ) (specMap_w φ))

/-- `specMapSpecZ φ` is `ofOverMap` of `Over.homMk` of `Spec.map φ`. -/
theorem specMapSpecZ_eq {R R' : CommRingCat.{u}} (φ : R ⟶ R') :
    specMapSpecZ φ = ofOverMap (Over.homMk (Spec.map φ) (specMap_w φ)) :=
  rfl

end AlgebraicGeometry.AlgebraicSpace
