/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.SeparableClosure.Map
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal

@[expose] public section

/-!
# Residue-field coordinates of strict henselizations

This leaf owns the neutral notion of a chosen identification between the
residue field of a strict henselization and an external field.  It is
independent of a presentation by pointed-etale algebras: those presentations
should supply a `Coordinate` rather than define a second coordinate notion.
-/

open IsLocalRing

universe u v w

noncomputable section

namespace IsStrictHenselizationOf.ResidueField

variable {L : Type u} [CommRing L] [IsLocalRing L]
variable {S : Type v} [CommRing S] [Algebra L S]
variable [IsStrictHenselizationOf L S]
variable {K : Type w} [Field K]
variable {baseMap : IsLocalRing.ResidueField L →+* K}

/-- A chosen coordinate from the residue field of a strict henselization to
an external field, compatible with a specified base residue-field map. -/
@[stacks 04GW "strict-henselization residue-field coordinate"]
structure Coordinate (baseMap : IsLocalRing.ResidueField L →+* K) where
  /-- The selected equivalence from the target residue field to the external
  field. -/
  equiv : IsLocalRing.ResidueField S ≃+* K
  /-- The selected coordinate agrees with the prescribed map out of the base
  residue field. -/
  commutes :
    equiv.toRingHom.comp (IsLocalRing.ResidueField.map (algebraMap L S)) =
      baseMap

namespace Coordinate

/-- Constructs a residue-field coordinate from an equivalence and its
compatibility equation. -/
def ofEquiv
    (equiv : IsLocalRing.ResidueField S ≃+* K)
    (commutes : equiv.toRingHom.comp (IsLocalRing.ResidueField.map (algebraMap L S)) =
      baseMap) : Coordinate (S := S) baseMap :=
  { equiv, commutes }

/-- The target coordinate transported to the residue field of the target
maximal ideal. -/
@[stacks 04GW "maximal-ideal strict-henselization residue-field coordinate"]
noncomputable def maximalIdealEquiv (coordinate : Coordinate (S := S) baseMap) :
    (IsLocalRing.maximalIdeal S).ResidueField ≃+* K :=
  (IsLocalRing.ResidueField.maximalIdealAlgEquiv S).symm.toRingEquiv.trans
    coordinate.equiv

end Coordinate

end IsStrictHenselizationOf.ResidueField
