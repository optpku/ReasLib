/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Connected
public import ReasLib.RingTheory.Ideal.MinimalPrime.TwoMinimalPrimes
import StacksCheckRecall

@[expose] public section

open scoped ENat

universe u

/- Exercise 111.12.7: interpret the two distinct minimal primes as the complete
pair `minimalPrimes R = {p, q}`; then the quotient sequence is short exact. -/

