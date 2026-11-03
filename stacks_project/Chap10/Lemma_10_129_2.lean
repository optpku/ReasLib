/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.Topology.KrullDimension.Equidimensional
public import ReasLib.RingTheory.CohenMacaulay.Ring
public import ReasLib.RingTheory.RingHom.Fiber.Local
public import ReasLib.RingTheory.KrullDimension.Fiber
import StacksCheckRecall

@[expose] public section

/-! @stack 00RA

The regular-sequence locus is kept as a concrete subset of the canonical zero-locus subtype
`PrimeSpectrum.zeroLocus (Ideal.ofList fs : Set S)`.  The membership theorem is the direct
pointwise bridge, and the labeled result records its openness under the fiberwise hypotheses.
-/

universe u v

open PrimeSpectrum
open scoped PrimeSpectrum TensorProduct

section

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S]

/-- The source-facing locus inside `V(Ideal.ofList fs)` where the images of `fs` form a regular
sequence in the corresponding local fiber ring. -/
def fiberLocalRingRegularSequenceLocus (R : Type u) [CommRing R]
    (S : Type v) [CommRing S] [Algebra R S] (fs : List S) :
    Set (PrimeSpectrum.zeroLocus (Ideal.ofList fs : Set S)) :=
  { q | q.1.IsRegularInFiberLocalRing R fs }

end
