/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.StalkBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Henselization.Comparison
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-!
# Abelian sheaves for direct-image specialization

For specialization comparisons of direct images, this module supplies the
left-exact sheafification of abelian presheaves on the small étale site
and the resulting abelian category of sheaves. The sheafification uses
filtered colimits over refinements of covers, which are preserved by the
forgetful functor from abelian groups to sets.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits AlgebraicGeometry

noncomputable section

/- Private implementation visibility justification: comparison types use canonical
sheafification and abelian-category evidence without exporting auxiliary infrastructure. -/
set_option backward.privateInPublic true

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- Abelian-group presheaves on the small étale site have canonical left-exact sheafification. -/
private abbrev sectionsSheafification (T : Scheme.{u}) :
    HasSheafify T.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (@instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
          T.Etale inferInstance T.smallEtaleTopology AddCommGrpCat.{u + 1} inferInstance
          (fun P U cover ↦ inferInstance) (fun U ↦ inferInstance)
          _ _ inferInstance inferInstance
          (fun U ↦ @PreservesFilteredColimitsOfSize.preserves_filtered_colimits _ _ _ _
            (CategoryTheory.forget AddCommGrpCat.{u + 1})
            AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
            (T.smallEtaleTopology.Cover U)ᵒᵖ inferInstance
            (@isFiltered_op_of_isCofiltered (T.smallEtaleTopology.Cover U) inferInstance
              (isCofiltered_of_semilatticeInf_nonempty (T.smallEtaleTopology.Cover U)))) inferInstance
          (fun {U} cover ↦ inferInstance) inferInstance inferInstance (fun U ↦ inferInstance))

/-- Abelian étale sheaves form an abelian category via left-exact sheafification. -/
private abbrev sectionsAbelian (T : Scheme.{u}) :
    CategoryTheory.Abelian (Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  @sheafIsAbelian _ _ _ _ inferInstance _ (sectionsSheafification T)

variable {X S : Scheme.{u}} (f : X ⟶ S) (s t : GeometricPoint S)

end AlgebraicGeometry.Scheme.Etale

end
