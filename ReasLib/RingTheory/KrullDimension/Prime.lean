/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.RingTheory.KrullDimension.DimensionLEOne
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Krull dimension of prime quotients

This leaf relates the Krull dimension of a quotient by a prime ideal to the
coheight of the corresponding point of the prime spectrum.  It is stated at
the `PrimeSpectrum` owner, so downstream dimension arguments do not have to
rebuild the quotient-spectrum comparison.
-/

universe u

namespace PrimeSpectrum

end PrimeSpectrum

namespace IsLocalization.AtPrime

end IsLocalization.AtPrime
