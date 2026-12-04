/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Localization.Basic
public import ReasLib.RingTheory.QuasiFinite.FiniteType

/-!
# Quasi-finiteness and local rings

This module re-exports essentially finite type ring homomorphisms and their induced
maps on residue fields, along with ring localization and the Zariski topology on
prime spectra. It also exports the finite-type quasi-finiteness predicates for
algebras and at individual primes.
-/

open IsLocalRing

universe u v

@[expose] public section

section

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
variable [Algebra A B] [IsLocalRing A] [IsLocalRing B]
variable [IsLocalHom (algebraMap A B)] [IsNoetherianRing A]
variable [Algebra.EssFiniteType A B]
variable [Module.Finite (ResidueField A) (ResidueField B)]

namespace Algebra.EssFiniteType

end Algebra.EssFiniteType

end

end
