/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.Tactic.CrossRefAttribute

/-!
# Dense open subsets in constructible images

@stack 00FH
-/

@[expose] public section

universe u v

open Set Topology TopologicalSpace

namespace PrimeSpectrum

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {E : Set (PrimeSpectrum S)} {ξ : PrimeSpectrum R}

end PrimeSpectrum
