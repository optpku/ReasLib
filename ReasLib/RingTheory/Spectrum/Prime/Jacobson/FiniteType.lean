/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.Topology.JacobsonSpace
import Mathlib.Tactic.CrossRefAttribute

/-!
# Closed points under finite type maps

A finite type map from a Jacobson ring contracts closed points to closed points, and the induced
residue-field extensions are finite.

@stack 00GB
-/

@[expose] public section

universe u v

namespace PrimeSpectrum

open Set Topology

section Algebra

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [IsJacobsonRing R] [Algebra.FiniteType R S]

end Algebra

section RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable [IsJacobsonRing R]

end RingHom

end PrimeSpectrum
