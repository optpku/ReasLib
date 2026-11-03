/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.LocallyNilpotent
public import ReasLib.RingTheory.RingHom.ShiftPower.PowerSurjective
public import ReasLib.RingTheory.RingHom.Spectrum.PowerRange
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Spectral homeomorphisms from shift-power generation

This leaf specializes the bundled positive-power-surjective spectral API to
shift-power generation.  It is separate from the larger spectrum aggregation
file so its proof obligation can be scheduled independently.
@stack 0BRH
-/

@[expose] public section

open PrimeSpectrum

universe u v

namespace RingHom.ShiftPower.Spectrum

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom.ShiftPower.Spectrum
