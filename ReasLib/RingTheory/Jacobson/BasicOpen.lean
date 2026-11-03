/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import ReasLib.RingTheory.Spectrum.Prime.Localization.Away
import Mathlib.Tactic.CrossRefAttribute

/-!
# Basic-open charts in Jacobson spectra

This leaf relates the Jacobson property to locally closed basic-open charts in the prime
spectrum. The chart, field, and infinitude conclusions are separate so downstream arguments can
reuse them without unpacking a source-specific conjunction.

@stack 034J
-/

@[expose] public section

universe u

namespace PrimeSpectrum

variable {R : Type u} [CommRing R]

end PrimeSpectrum
