/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Operations
public import ReasLib.RingTheory.Spectrum.Prime.Localization.Homeomorph
import StacksCheckRecall

@[expose] public section

/-!
@stack 02LX

# The total quotient ring from the minimal-prime localizations

The chapter keeps the concrete product equivalence from the source. Spectrum
and localization transport used to construct it are recalled from their owners.
-/

universe u

noncomputable section

variable (R : Type u) [CommRing R]

-- Local declaration justification (source-local instance): `minimalPrimes R` stores primality as
-- subtype data, while `Localization.AtPrime p.1` requests the same fact through typeclass search.
local instance (p : minimalPrimes R) : p.1.IsPrime :=
  p.2.isPrime

variable [Finite (minimalPrimes R)]

@[stacks 00E3 "spectrum of a localization"]
#check @PrimeSpectrum.localizationHomeomorph

#check @Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes

end
