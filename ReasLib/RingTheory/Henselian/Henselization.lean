/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.IndEtale.Basic
public import ReasLib.RingTheory.RingHom.Local.MaximalIdeal

@[expose] public section

/-!
# Henselizations of Local Rings

This module owns the reusable proposition that a local algebra is a henselization of its base,
the existence theorem, and its residue-field interface.  Particular filtered-colimit
constructions are proof infrastructure rather than competing public owners.
-/

open IsLocalRing

universe u v

section

variable (R : Type u) [CommRing R] [IsLocalRing R]
variable (S : Type v) [CommRing S] [Algebra R S]

/-- A local `R`-algebra `S` is a henselization of `R` when its structural map is local and
ind-etale, its target is henselian, it identifies maximal ideals, and it induces an isomorphism
on residue fields. -/
@[stacks 04GN "henselization owner"]
class IsHenselizationOf : Prop extends HenselianLocalRing S, IsLocalHom (algebraMap R S) where
  isFilteredColimitOfEtale : RingHom.IndEtale (algebraMap R S)
  map_maximalIdeal :
    Ideal.map (algebraMap R S) (maximalIdeal R) = maximalIdeal S
  residueField_bijective :
    Function.Bijective (ResidueField.map (algebraMap R S))

namespace IsHenselizationOf

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {S : Type v} [CommRing S] [Algebra R S] [IsHenselizationOf R S]

/-- The structural map of a henselization is local. -/
@[stacks 04GN "locality of a henselization map"]
instance isLocalHom : IsLocalHom (algebraMap R S) :=
  IsHenselizationOf.toIsLocalHom

/-- The canonical residue-field equivalence induced by a henselization. -/
@[stacks 04GN "henselization residue-field equivalence"]
noncomputable def residueFieldEquiv : ResidueField R ≃+* ResidueField S :=
  RingEquiv.ofBijective (ResidueField.map (algebraMap R S))
    IsHenselizationOf.residueField_bijective

end IsHenselizationOf

end
