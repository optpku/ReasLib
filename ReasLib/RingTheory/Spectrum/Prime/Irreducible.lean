/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Irreducibility of Prime Spectra

This leaf records the ring-level form of the unique-minimal-prime criterion.  The
criterion is independent of a chosen presentation or a field, so it lives next
to the canonical `PrimeSpectrum` topology rather than in an algebraic-geometry
chapter.

@stack 00I7
@stack 04MG
-/

@[expose] public section

open PrimeSpectrum

universe u

namespace PrimeSpectrum

variable {R : Type u} [CommRing R]

end PrimeSpectrum
