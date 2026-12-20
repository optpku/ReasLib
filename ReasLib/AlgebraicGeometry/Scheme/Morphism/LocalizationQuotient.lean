/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Submersive

/-!
# The localization–quotient coproduct over a spectrum

For a commutative ring `A` and a prime ideal `p`, this module defines the coproduct
of the spectra of `Aₚ` and `A/p` over `Spec A`. Its structure morphism is
induced by the localization and quotient homomorphisms. On points, the two
summands give the primes contained in `p` and the primes containing `p`,
respectively.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.LocalizationQuotientCoprod

noncomputable section

variable (A : Type u) [CommRing A] (p : Ideal A) [p.IsPrime]

/-- The coproduct of the spectra of a ring localized at a prime and its quotient
by that prime. -/
def source : Scheme.{u} :=
  Spec (CommRingCat.of (Localization.AtPrime p)) ⨿ Spec (CommRingCat.of (A ⧸ p))

/-- The morphism from the localization-quotient coproduct to the spectrum of the
ring, induced by the localization and quotient ring maps. -/
def hom : source A p ⟶ Spec (CommRingCat.of A) :=
  coprod.desc
    (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.AtPrime p))))
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk p)))

variable [IsDomain A] [ValuationRing A]

end

end AlgebraicGeometry.LocalizationQuotientCoprod
