/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Spectrum.Prime.Connected.Product
import StacksCheckRecall

@[expose] public section

universe u

/- Exercise 111.6.27: for a nonzero ring `A`, `PrimeSpectrum A` is disconnected if and only if
`A ≃+* B × C` for some nonzero rings `B` and `C`. -/

/- Companion: `PrimeSpectrum (R × S)` is homeomorphic to the disjoint union of
`PrimeSpectrum R` and `PrimeSpectrum S`. -/
#check @PrimeSpectrum.primeSpectrumProdHomeo

/- Companion: `PrimeSpectrum R` is nonempty if and only if `R` is nontrivial. -/
#check @PrimeSpectrum.nonempty_iff_nontrivial
