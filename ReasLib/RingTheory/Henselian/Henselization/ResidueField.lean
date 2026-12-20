/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Henselian.Henselization

@[expose] public section

/-!
# Residue-field scalar transport along henselizations

The residue-field equivalence of a henselization transports scalar structures
on a target commutative algebra.  The transported algebra is deliberately a named
non-instance: distinct henselizations or residue-field identifications can
give competing algebra structures on the same target.

@stack 04GN
-/

noncomputable section

open IsLocalRing

universe u v w

namespace IsHenselizationOf.ResidueField

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {Rh : Type v} [CommRing Rh] [Algebra R Rh] [IsHenselizationOf R Rh]

/-- Tag 04GN: transport a residue-field algebra structure backwards along the
canonical residue-field equivalence of a henselization.  This is not a global
instance because the transport depends on the chosen henselization. -/
@[stacks 04GN "henselization residue-field scalar transport", implicit_reducible]
noncomputable def transportAlgebra
    {K : Type w} [CommRing K] [Algebra (ResidueField R) K] :
    Algebra (ResidueField Rh) K :=
  Algebra.compHom K (IsHenselizationOf.residueFieldEquiv (R := R) (S := Rh)).symm.toRingHom

end IsHenselizationOf.ResidueField
