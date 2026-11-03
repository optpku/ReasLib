/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.Quotient.PrimeSpectrum
public import ReasLib.RingTheory.Regular.JRing
public import ReasLib.RingTheory.Spectrum.Prime.Neighborhood
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Quotient criteria for J-rings

@stack 07P8
@stack 07P9

The regular-locus trace criterion is kept separate from its prime-quotient
consequence so that downstream arguments can use either level directly.
-/

universe u

open PrimeSpectrum
open scoped PrimeSpectrum

namespace IsJ1Ring

end IsJ1Ring
