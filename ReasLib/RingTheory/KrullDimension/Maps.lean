/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.KrullDimension.Maps

@[expose] public section

/-!
# Krull dimension under maps of spectra

This leaf transports the topological dimension comparison for a surjective
spectral map that lifts specializations or generalizations to the associated
ring-theoretic Krull dimensions.

@stack 00OH
-/

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom
