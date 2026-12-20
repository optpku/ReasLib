/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Residue-field spectra of an étale scheme over a field

For an étale scheme over a field, each residue-field spectrum maps to the base
through its canonical map to the scheme. The maps to the scheme assemble into
`fromComponents`, a map from their coproduct. This map is surjective on points
because the unique point of each residue-field spectrum maps to its indexing point.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.Etale.OverField

variable {K : Type u} [Field K] (Y : (Spec (.of K)).Etale)

/-- The specified residue-field spectrum lies over the original ground field. -/
def componentMap (y : Y.left) : Spec (Y.left.residueField y) ⟶ Spec (.of K) :=
  Y.left.fromSpecResidueField y ≫ Y.hom

/-- Descend the actual residue-field inclusions out of their disjoint union. -/
def fromComponents : (∐ fun y : Y.left ↦ Spec (Y.left.residueField y)) ⟶ Y.left :=
  Sigma.desc (fun y ↦ Y.left.fromSpecResidueField y)

/-- Every point is covered by its own residue-field spectrum, with a specified preimage. -/
theorem fromComponents_range : Set.range (fromComponents Y) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  refine ⟨Sigma.ι (fun z : Y.left ↦ Spec (Y.left.residueField z)) y default, ?_⟩
  change (Sigma.ι (fun z : Y.left ↦ Spec (Y.left.residueField z)) y ≫ fromComponents Y) default = y
  rw [fromComponents, Sigma.ι_comp_desc]
  exact Y.left.fromSpecResidueField_apply y default

end AlgebraicGeometry.Scheme.Etale.OverField
