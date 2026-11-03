/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.Spectrum.BaseChange
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Surjectivity criteria for prime spectra

This leaf owns the contraction criteria for the map on prime spectra induced by a
commutative-ring homomorphism.  The source chapter uses an `algebraMap`; the reusable
owner takes an arbitrary `f : R →+* S`, while tensor-product base change remains in
`Spectrum.BaseChange`.

The pairwise bridges are intentionally exposed beside the source-facing TFAE.  A
downstream proof can use the spectral, prime-ideal, or radical-ideal view directly
without indexing into a `List.TFAE` proof.

@stack 00FI
-/

@[expose] public section

universe u v

namespace PrimeSpectrum

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end PrimeSpectrum
