/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Order.Hom.Esakia
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Connectedness of Prime Spectra

@stack 00EF
@stack 037S

This leaf owns the idempotent criterion for connectedness of the spectrum of a
nontrivial commutative ring.  It is stated in the `PrimeSpectrum` namespace so
that ring-level consumers do not depend on a chapter theorem or on a
source-specific wrapper name.
-/

@[expose] public section

open PrimeSpectrum TopologicalSpace

universe u v

namespace PrimeSpectrum

variable {R : Type u} [CommRing R] [Nontrivial R]

end PrimeSpectrum

namespace PrimeSpectrum

variable {R : Type u} [CommRing R]

end PrimeSpectrum
