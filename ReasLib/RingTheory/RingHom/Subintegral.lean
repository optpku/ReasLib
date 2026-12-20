/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Ideal.LocallyNilpotent
public import ReasLib.RingTheory.RingHom.BaseChange
public import ReasLib.RingTheory.RingHom.Fiber.ResidueField
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Subintegral ring homomorphisms

This leaf packages the standard subintegral condition: integrality, a
bijection on prime spectra, and isomorphisms on residue fields. It is the
neutral owner for conclusions that should not be represented by a repeated
large conjunction.
-/

@[expose] public section

open PrimeSpectrum
open scoped TensorProduct

universe u v w

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- A subintegral ring homomorphism is integral, bijective on prime spectra, and induces
bijective maps on residue fields. -/
structure IsSubintegral (f : R →+* S) : Prop where
  /-- The ring map is integral. -/
  isIntegral : f.IsIntegral
  /-- Contraction along the ring map is a bijection on prime spectra. -/
  comap_bijective : Function.Bijective (comap f)
  /-- Every induced residue-field map is bijective. -/
  residueField_maps_bijective : ResidueField.MapsBijective f

namespace IsSubintegral

/-- The canonical residue-field equivalence attached to a subintegral map. -/
noncomputable def residueField_equiv
    {f : R →+* S} (h : f.IsSubintegral) (q : PrimeSpectrum S) :
    let p : PrimeSpectrum R := comap f q
    p.asIdeal.ResidueField ≃+* q.asIdeal.ResidueField :=
  ResidueField.MapsBijective.equiv h.residueField_maps_bijective q

end IsSubintegral

end RingHom
