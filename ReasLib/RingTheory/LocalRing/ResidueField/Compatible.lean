/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Compatible prescribed maps of residue fields

This leaf owns the compatibility condition for a prescribed residue-field map
over a local cospan.  It is stated for arbitrary local maps, without imposing
algebra structures, scalar towers, strict henselizations, or tensor products.
More structured comparison APIs should consume this predicate rather than
repeat its induced-residue-field equation.

@stack 04GU
-/

universe u v w x y z

namespace IsLocalRing.ResidueField

section

variable {R : Type u} {S : Type v} {A : Type w} {B : Type x}
variable [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [IsLocalRing R] [IsLocalRing S] [IsLocalRing A] [IsLocalRing B]

/-- A prescribed residue-field map is compatible with a square of local ring
homomorphisms when it intertwines the three induced residue-field maps. -/
noncomputable def Compatible
    (base : R →+* S) (source : R →+* A) (target : S →+* B)
    (residueMap : IsLocalRing.ResidueField A →+* IsLocalRing.ResidueField B)
    [IsLocalHom base] [IsLocalHom source] [IsLocalHom target] : Prop :=
  residueMap.comp (map source) = (map target).comp (map base)

namespace Compatible

section Coordinates

variable {K : Type y} {L : Type z}
variable [NonAssocSemiring K] [NonAssocSemiring L]

end Coordinates

end Compatible

end

end IsLocalRing.ResidueField
