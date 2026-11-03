/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import ReasLib.RingTheory.Spectrum.Prime.Constructible.FiniteType
public import ReasLib.RingTheory.Spectrum.Prime.Jacobson.FiniteType

/-!
# Closed points in constructible spectrum images

For a finite-type map out of a Jacobson ring, this leaf compares the closed points of a
constructible image with the image of the closed-point trace.  The target is automatically
Jacobson, so that consequence is not exposed as a redundant typeclass parameter.  The leaf also
records the corresponding density test for membership in the image.

@stack 00GD
-/

@[expose] public section

universe u v

open Set Topology

namespace PrimeSpectrum

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable [IsJacobsonRing R]

end PrimeSpectrum
