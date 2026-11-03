/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Closed-point criteria for faithfully flat ring maps

@stack 00HQ

This leaf turns the topological closed-point criterion for a generalizing map
into a ring-hom criterion for flat and faithfully flat maps.
-/

universe u v

section

open PrimeSpectrum

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end
