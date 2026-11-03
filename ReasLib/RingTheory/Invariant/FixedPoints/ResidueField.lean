/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Invariant.FixedPoints.Subalgebra
public import ReasLib.RingTheory.LocalRing.ResidueField.Map

@[expose] public section

/-!
# Residue fields of nested fixed subalgebras

This leaf owns the residue-field algebra induced by a subgroup inclusion.  The construction is
named data rather than a global instance because one residue-field carrier can occur in several
different towers.  A companion theorem records coherence along a chain of subgroup inclusions.
@stack 0BU6
-/

universe u v w

namespace FixedPoints.ResidueField

variable {A : Type u} {B : Type v} {G : Type w}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [Group G] [MulSemiringAction G B] [SMulCommClass G A B]

-- Proof strategy: rewrite each named residue algebra map with
-- `Ideal.ResidueField.algebraMap_algebraOfLiesOver`.  Apply `Ideal.ResidueField.map_comp` to the
-- three canonical fixed-subalgebra inclusions, using
-- `subalgebra_isScalarTower_of_le_of_le` to identify their composite, then conclude with
-- `IsScalarTower.of_algebraMap_eq'`.

end FixedPoints.ResidueField
