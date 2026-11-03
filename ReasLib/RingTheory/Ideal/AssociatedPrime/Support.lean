/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.Support
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
import Mathlib.Tactic.CrossRefAttribute

/-!
# Minimal support points and associated primes

This leaf compares minimal points using one carrier, `PrimeSpectrum R`.  The associated-prime
sets consist of ideals, so their point views are formed by preimage along
`PrimeSpectrum.asIdeal`.  This avoids transporting `Minimal` between ideals and bundled prime
points in every downstream filtration or dimension argument.
-/

@[expose] public section

universe u v

namespace Module

end Module

namespace associatedPrimes

end associatedPrimes

namespace associatedPrimesOfModule

end associatedPrimesOfModule

