/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import ReasLib.RingTheory.Ideal.FiniteGeneration.PowerFamily

@[expose] public section

/-!
# Prime ideals in quotient rings

This leaf records the prime-complement comparison for the canonical quotient
map.  It is independent of any fiber construction and is intended for direct
use by localization arguments.
-/

universe u v

namespace PrimeSpectrum

variable {A : Type u} [CommRing A]

/-- The prime of `A ⧸ I` induced by a prime `q` of `A` containing `I`. -/
def quotientOfLE (I : Ideal A) (q : PrimeSpectrum A) (hIq : I ≤ q.asIdeal) :
    PrimeSpectrum (A ⧸ I) :=
  ⟨Ideal.map (Ideal.Quotient.mk I) q.asIdeal,
    Ideal.isPrime_map_quotientMk_of_isPrime hIq⟩

namespace PowerSpan

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- The prime of the quotient by a mapped positive-power span induced by a
target prime containing all mapped generators. -/
@[stacks 07F8 "mapped power-span quotient prime"]
def quotient (f : R →+* S) (q : PrimeSpectrum S) {r : ℕ}
    (π : Fin r → R) (e : ℕ+) (hπ : ∀ i, f (π i) ∈ q.asIdeal) :
    PrimeSpectrum (S ⧸ Ideal.map f (Ideal.finPowerSpan π e)) :=
  PrimeSpectrum.quotientOfLE
    (Ideal.map f (Ideal.finPowerSpan π e)) q
    (Ideal.map_finPowerSpan_le f π e q.asIdeal hπ)

end PowerSpan

end PrimeSpectrum
