/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Spec
public import ReasLib.AlgebraicGeometry.Scheme.Spec.IdealSubobject
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealPower
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.UniverseLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSubobject.Pullback

/-!
# Ideal-power products from an affine ideal

An ideal `I ⊆ A` determines the closed immersion `Spec(A ⧸ I) ⟶ Spec A` as a
morphism of algebraic spaces, the inverse-image ideal `I 𝒪_X`, and the products
`I^n F`. Homogeneous multiplication by an element of `I^m` is the corresponding
global-section action, factored through the product filtration.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.IdealPowerCohomology

variable {A : Type u} [CommRing A]

/-- The closed immersion `Spec(A ⧸ I) ⟶ Spec A`, as a morphism of algebraic spaces over
`Spec A`. -/
def affineQuotient (I : Ideal A) :
    ofOver (Over.mk (Spec.quotientMap (R := CommRingCat.of A) I)) ⟶
      ofOver (Over.mk (𝟙 (Spec (CommRingCat.of A)))) :=
  ofOverHomMk (Spec.quotientMap (R := CommRingCat.of A) I) (Category.comp_id _)

variable {X : AlgebraicSpace (Spec (CommRingCat.of A))}

end AlgebraicGeometry.AlgebraicSpace.Modules.IdealPowerCohomology
