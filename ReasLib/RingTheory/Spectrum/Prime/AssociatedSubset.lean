/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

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
