/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Specializing localizations of affine locally closed strata

For a commutative ring `A`, an element `f : A`, and an ideal `I`, the standard
locally closed set `D(f) ∩ V(I)` has global sections `(A ⧸ I)_f`.  The
multiplicative set of elements of `A` that become units there yields the
`A`-algebra of points specializing to that stratum.
-/

@[expose] public section

universe u

namespace PrimeSpectrum

variable {A : Type u} [CommRing A]

/-- The standard locally closed subset `D(f) ∩ V(I)` of `PrimeSpectrum A`. -/
def basicLocallyClosed (f : A) (I : Ideal A) : Set (PrimeSpectrum A) :=
  (basicOpen f : Set (PrimeSpectrum A)) ∩ zeroLocus (I : Set A)

/-- The set of points of `PrimeSpectrum A` that specialize to a point of `Z`. -/
def specializesTo (Z : Set (PrimeSpectrum A)) : Set (PrimeSpectrum A) :=
  {p | ∃ q ∈ Z, p ⤳ q}

end PrimeSpectrum

namespace Localization

variable {A : Type u} [CommRing A]

/-- The canonical map `A →+* (A ⧸ I)_f` through the quotient `A ⧸ I`. -/
def toAwayQuotient (f : A) (I : Ideal A) :
    A →+* Localization.Away (Ideal.Quotient.mk I f) :=
  (algebraMap (A ⧸ I) (Localization.Away (Ideal.Quotient.mk I f))).comp
    (Ideal.Quotient.mk I)

/-- The multiplicative set of elements of `A` that become units in
`(A ⧸ I)_f`. -/
def specializingSubmonoid (f : A) (I : Ideal A) : Submonoid A :=
  Submonoid.comap (toAwayQuotient f I)
    (IsUnit.submonoid (Localization.Away (Ideal.Quotient.mk I f)))

/-- The `A`-algebra of points specializing to `D(f) ∩ V(I)`, as the
localization of `A` at `specializingSubmonoid f I`. -/
abbrev specializing (f : A) (I : Ideal A) : Type u :=
  Localization (specializingSubmonoid f I)

namespace Specializing

/-- The canonical surjection `specializing f I →+* (A ⧸ I)_f` induced by
`toAwayQuotient`. -/
noncomputable def toAwayQuotient (f : A) (I : Ideal A) :
    specializing f I →+* Localization.Away (Ideal.Quotient.mk I f) :=
  IsLocalization.lift (M := specializingSubmonoid f I)
    (g := Localization.toAwayQuotient f I) fun y ↦
      (IsUnit.mem_submonoid_iff _).mp (Submonoid.mem_comap.mp y.property)

end Specializing

end Localization
