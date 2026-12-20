/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Criteria for quasi-compact scheme morphisms
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology
open scoped AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.QuasiCompact

/-- A quasi-compact composite with surjective left factor has quasi-compact right factor. -/
@[stacks 04ZD]
theorem of_comp_surjective
    {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    [Surjective f] (hfg : QuasiCompact (f ≫ g)) : QuasiCompact g := by
  constructor
  intro U hU hU'
  have hpre : IsCompact ((f ≫ g) ⁻¹' U) :=
    hfg.isCompact_preimage U hU hU'
  have himage : f '' ((f ≫ g) ⁻¹' U) = g ⁻¹' U := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp, Set.image_preimage_eq]
    exact f.surjective
  rw [← himage]
  exact hpre.image f.continuous

end AlgebraicGeometry.QuasiCompact
