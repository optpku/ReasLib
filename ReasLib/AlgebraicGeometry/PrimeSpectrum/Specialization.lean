/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.Sober
public import ReasLib.RingTheory.Spectrum.Prime.ClosedPoint

/-!
# Specialization on the prime spectrum

This module re-exports the Zariski topology on prime spectra and the closed-point
interface for prime spectra. It also exposes the general theory of Jacobson and
sober spaces, including the use of closed points in Jacobson spaces and generic
points of irreducible closed sets in sober spaces.
-/

@[expose] public section

universe u

namespace PrimeSpectrum

variable (R : Type u) [CommSemiring R]

end PrimeSpectrum
