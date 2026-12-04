/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Defs

/-!
# Ring localization and prime spectra

This module re-exports the basic theory of localizing a commutative ring at a
submonoid, including the uniqueness of localization up to algebra equivalence.
It also re-exports the type of prime ideals and its order by ideal inclusion.
-/

@[expose] public section

universe u

open PrimeSpectrum

namespace IsLocalization

variable {A SA TA : Type u} [CommRing A] [CommRing SA] [CommRing TA]
variable [Algebra A SA] [Algebra A TA]

end IsLocalization
