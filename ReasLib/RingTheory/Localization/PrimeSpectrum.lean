/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Defs

@[expose] public section

universe u

open PrimeSpectrum

namespace IsLocalization

variable {A SA TA : Type u} [CommRing A] [CommRing SA] [CommRing TA]
variable [Algebra A SA] [Algebra A TA]

end IsLocalization
