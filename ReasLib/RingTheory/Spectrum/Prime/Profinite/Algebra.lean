/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Order.Antichain
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.Topology.Connected.TotallyDisconnected
public import ReasLib.RingTheory.Algebraic.ResidueField

/-!
# Profinite spectra along algebra maps

This module records preservation of total disconnectedness of prime spectra
under fiberwise incomparability, residue-field algebraicity, étale-related
hypotheses, and filtered colimits.
-/

@[expose] public section

open CategoryTheory Limits CommRingCat Topology

universe u v

namespace Algebra

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Fibers of `Spec(S) → Spec(R)` are antichains for inclusion of primes. -/
def IsAntichainOnFibers (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∀ p : PrimeSpectrum R,
    IsAntichain (· ≤ ·) (PrimeSpectrum.comap (algebraMap R S) ⁻¹' {p})

namespace IsAntichainOnFibers

end IsAntichainOnFibers

end Algebra

namespace PrimeSpectrum

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end PrimeSpectrum

namespace PrimeSpectrum

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

end PrimeSpectrum

namespace PrimeSpectrum

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {J : Type v} [Category.{v} J] [IsFiltered J]

end PrimeSpectrum
