/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.ConstructibleTopology.Maps

/-!
# Finite-Generator Forms of Constructible Prime-Spectrum Subsets

Mathlib's `PrimeSpectrum.ConstructibleSetData` is the canonical finite-data
presentation of a constructible subset.  This leaf exposes the equivalent
finite-generator form used naturally by commutative-algebra applications.

@stack 0G1P
@stack 00F7
@stack 00F8
-/

@[expose] public section

open Topology

universe u

namespace PrimeSpectrum.Constructible

variable {R : Type u} [CommSemiring R]

end PrimeSpectrum.Constructible

namespace PrimeSpectrum

universe v

end PrimeSpectrum
