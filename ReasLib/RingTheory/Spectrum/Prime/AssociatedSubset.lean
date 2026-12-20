/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# An associated subset of the prime spectrum

For ideals `I` and `J`, `PrimeSpectrum.associatedSubset I J` consists of the primes
whose closures meet the zero locus of `I` only in the zero locus of `J`.
Equivalently, every prime containing both the given prime and `I` also contains
`J`.
-/

@[expose] public section

universe u

namespace PrimeSpectrum

variable {A : Type u} [CommRing A]

/-- The primes whose closed subsets meet `zeroLocus I` only inside
`zeroLocus J ∩ zeroLocus I`. -/
def associatedSubset (I J : Ideal A) : Set (PrimeSpectrum A) :=
  {p |
    zeroLocus p.asIdeal ∩ zeroLocus (I : Set A) ⊆
      zeroLocus (J : Set A) ∩ zeroLocus (I : Set A)}

end PrimeSpectrum
