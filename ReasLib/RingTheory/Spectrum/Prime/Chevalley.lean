/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# Chevalley's theorem for prime spectra

A ring homomorphism of finite presentation induces a map on prime spectra that
takes constructible subsets to constructible subsets. The map sends each prime
ideal of the target ring to its contraction in the source ring. This module
provides a finite-presentation wrapper for Mathlib's Chevalley theorem.
-/

@[expose] public section

universe u v

namespace PrimeSpectrum

/-- A finite-presentation ring homomorphism sends constructible subsets of the
target spectrum to constructible subsets of the source spectrum. -/
theorem isConstructible_comap_image_of_finitePresentation
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.FinitePresentation) {s : Set (PrimeSpectrum S)}
    (hs : Topology.IsConstructible s) :
    Topology.IsConstructible (PrimeSpectrum.comap f '' s) :=
  PrimeSpectrum.isConstructible_comap_image hf hs

end PrimeSpectrum
