/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.LocallyNilpotent
public import ReasLib.RingTheory.RingHom.Fiber.PurelyInseparable
public import ReasLib.RingTheory.RingHom.PowerGeneration.BaseChange
public import ReasLib.RingTheory.RingHom.Spectrum.BaseChange
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Spectral consequences of prime-power generation

This leaf packages the consequences of prime-power and scalar-image generation
which do not depend on the presentation of a particular chapter.

@stack 0BRA
-/

@[expose] public section

open PrimeSpectrum

universe u v w

namespace RingHom

namespace PowerGeneration

namespace Spectrum

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace BaseChange

end BaseChange

end Spectrum

end PowerGeneration

end RingHom
