/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.Pi
public import ReasLib.AlgebraicGeometry.Scheme.ProductSpectrum.SigmaSpec
public import ReasLib.AlgebraicGeometry.Scheme.WLocalAffine.Stratum

/-!
# Closed subschemes of finite vanishing-pattern stages

The coproduct of the affine strata `Z(E', E'')` is a closed subscheme of
`X_E = Spec(∏ A_Z^~)`.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.WLocalAffine

variable {A : Type u} [CommRing A]

/-- The closed subscheme `Z_E` attached to a finite subset, as the coproduct of
the affine vanishing-pattern strata. -/
noncomputable abbrev closed (E : Finset A) : Scheme.{u} :=
  ∐ fun p : VanishingPattern E ↦ stratum p

/-- The product of the canonical surjections `A_Z^~ → (A ⧸ I)_f` over vanishing
patterns of `E`. -/
noncomputable def piToSections (E : Finset A) :
    ((p : VanishingPattern E) → componentRingCat p) →+*
      ((p : VanishingPattern E) → CommRingCat.of (stratumSections p)) :=
  RingHom.pi fun p ↦
    (toSections p).comp (Pi.evalRingHom (fun q : VanishingPattern E ↦ componentRingCat q) p)

/-- The identification of `Z_E` with the spectrum of the product of the
stratum section rings. -/
noncomputable def closedIso (E : Finset A) :
    closed E ≅
      ProductSpectrum.family fun p : VanishingPattern E ↦
        CommRingCat.of (stratumSections p) :=
  ProductSpectrum.sigmaSpecIso fun p : VanishingPattern E ↦
    CommRingCat.of (stratumSections p)

/-- The closed subscheme morphism `Z_E ⟶ X_E`. -/
noncomputable def closedι (E : Finset A) : closed E ⟶ scheme E :=
  sigmaSpec (fun p : VanishingPattern E ↦ CommRingCat.of (stratumSections p)) ≫
    Spec.map (CommRingCat.ofHom (piToSections E))

end AlgebraicGeometry.Scheme.WLocalAffine
