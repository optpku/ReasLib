/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Irreducible components and minimal primes

The irreducible components of the prime spectrum of a commutative semiring
correspond bijectively to its minimal prime ideals. The equivalence sends a
component to its vanishing ideal and a minimal prime to its zero locus.
-/

@[expose] public section

universe u

namespace PrimeSpectrum

/-- Irreducible components of the prime spectrum correspond to minimal prime ideals
via vanishing ideals, with inverse given by zero loci. -/
noncomputable def irreducibleComponentsEquivMinimalPrimes (R : Type u) [CommSemiring R] :
    irreducibleComponents (PrimeSpectrum R) ≃ minimalPrimes R :=
  (minimalPrimes.equivIrreducibleComponents R).toEquiv.symm

end PrimeSpectrum
