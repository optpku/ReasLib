/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Spectrum.Prime.Frobenius
import StacksCheckRecall

@[expose] public section

universe u

/- Exercise 111.62.5 (Frobenius) (1): if `p` is prime and `(p : R) = 0`, then
`RingHom.frobeniusOfPrime p hp : R →+* R` is the ring homomorphism `x ↦ x ^ p`. -/

/- Exercise 111.62.5 (Frobenius) (2): if `p` is prime and `(p : R) = 0`, then
`PrimeSpectrum.comap (RingHom.frobeniusOfPrime p hp)` is the identity map on
`PrimeSpectrum R`. -/

