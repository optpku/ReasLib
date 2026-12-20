/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalIso
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.RingHom.Locally
public import Mathlib.RingTheory.RingHom.OpenImmersion
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Local properties of ring homomorphisms

This file defines properties of commutative ring maps formulated using local
rings of the target or finiteness of the target ring.
-/

@[expose] public section

universe u

namespace RingHom

/-- An explicit commutative ring homomorphism is a local isomorphism when its
associated algebra is locally a standard open immersion. -/
def IsLocalIso {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A) : Prop :=
  @Algebra.IsLocalIso R A _ _ φ.toAlgebra

/-- A ring map is an isomorphism on local rings when the induced map at every
prime of its target is bijective. -/
def IsIsoOnLocalRings {R A : Type u} [CommRing R] [CommRing A] (φ : R →+* A) : Prop :=
  ∀ q : PrimeSpectrum A,
    Function.Bijective
      (Localization.localRingHom (PrimeSpectrum.comap φ q).asIdeal q.asIdeal φ rfl)

/-- A ring map is an affine open immersion when every target prime has a
source principal-open neighborhood on which the induced localization map is
bijective. -/
def IsOpenImmersion {R A : Type u} [CommRing R] [CommRing A] (φ : R →+* A) : Prop :=
  ∀ q : PrimeSpectrum A, ∃ f : R,
    φ f ∉ q.asIdeal ∧ Function.Bijective (Localization.awayMap φ f)

/-- A ring map has Noetherian target when its codomain is a Noetherian ring. -/
def TargetIsNoetherian {R A : Type u} [CommRing R] [CommRing A] (_ : R →+* A) : Prop :=
  IsNoetherianRing A

namespace IsLocalIso

end IsLocalIso

namespace IsIsoOnLocalRings

end IsIsoOnLocalRings

namespace IsOpenImmersion

end IsOpenImmersion

namespace TargetIsNoetherian

end TargetIsNoetherian

end RingHom
