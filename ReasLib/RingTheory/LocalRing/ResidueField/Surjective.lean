/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Residue fields of surjective local maps

This file records the residue-field consequence of surjectivity for a local ring map.

@stack 0DQ1
-/

@[expose] public section

universe u v

namespace RingHom.ResidueField

variable {R : Type u} {S : Type v}
variable [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

/-- A surjective local ring homomorphism induces a bijection on residue fields. -/
@[stacks 0DQ1 "residue fields of a surjective local map"]
theorem map_bijective_of_surjective
    (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f) :
    Function.Bijective (IsLocalRing.ResidueField.map f) := by
  constructor
  · exact (IsLocalRing.ResidueField.map f).injective
  · intro y
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨r, rfl⟩ := hf s
    exact ⟨IsLocalRing.residue R r, IsLocalRing.ResidueField.map_residue f r⟩

/-- A surjective homomorphism of commutative local rings induces a ring equivalence of
their residue fields. -/
noncomputable def mapEquivOfSurjective (f : R →+* S) (hf : Function.Surjective f) :
    IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField S :=
  RingEquiv.ofBijective
    (@IsLocalRing.ResidueField.map R S _ _ _ _ f (IsLocalHom.of_surjective f hf))
    (@map_bijective_of_surjective R S _ _ _ _ f (IsLocalHom.of_surjective f hf) hf)

end RingHom.ResidueField
