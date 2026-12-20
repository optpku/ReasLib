/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Normal.Ring

@[expose] public section

/-!
# Normal Locus

This leaf owns the normal locus of an affine prime spectrum.  It is defined
pointwise from `IsNormalRing` of the prime localization, so it applies to an
arbitrary commutative ring rather than only to domains or Noetherian rings.
The domain and Noetherian hypotheses enter only in the openness criteria.
-/

universe u

namespace PrimeSpectrum

section

variable (R : Type u) [CommRing R]

/-- The normal locus of `Spec(R)`, consisting of primes whose local rings are
normal. -/
@[stacks 0332 "normal locus"]
def normalLocus : Set (PrimeSpectrum R) :=
  {p | IsNormalRing (Localization.AtPrime p.asIdeal)}

end

section

variable {R : Type u} [CommRing R] [IsDomain R]

end

namespace NormalLocus

end NormalLocus

end PrimeSpectrum
