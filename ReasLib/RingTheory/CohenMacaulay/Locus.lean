/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CohenMacaulay.Module.Local
public import ReasLib.RingTheory.Ideal.MinimalPrime.Localization

@[expose] public section

/-!
# Cohen--Macaulay loci

This leaf owns the pointwise Cohen--Macaulay locus of an affine spectrum.  It
uses the local self-module predicate directly: requiring a global
`CohenMacaulayRing` instance here would be stronger than membership in the
locus and would make the API unusable for singular rings.
-/

universe u v

namespace PrimeSpectrum

section

variable (R : Type u) [CommRing R] [IsNoetherianRing R]

/-- The Cohen--Macaulay locus of `Spec(R)`, consisting of primes whose local rings are
Cohen--Macaulay as self-modules. -/
@[stacks 00RF "Cohen-Macaulay locus"]
def cohenMacaulayLocus : Set (PrimeSpectrum R) :=
  {p | Module.CohenMacaulay (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)}

end

end PrimeSpectrum

namespace Module.CohenMacaulay

variable {R : Type u} [CommRing R]

end Module.CohenMacaulay

namespace PrimeSpectrum

variable {R : Type u} [CommRing R]

end PrimeSpectrum

namespace PrimeSpectrum

section

variable {k : Type u} [Field k]
variable {S : Type v} [CommRing S] [a : Algebra k S] [hfinite : Algebra.FiniteType k S]

include a hfinite

end

end PrimeSpectrum
