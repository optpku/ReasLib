/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Standard.MorphismProperty
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Parasitic
public import ReasLib.CategoryTheory.Sites.Cech.Cofinal

/-!
# Cohomology of parasitic module presheaves

This module provides the functorial cohomology of the additive sheafification
of a module presheaf on a standard big site and its parasitic vanishing API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace PresheafOfModules

/-- The functor sending a module presheaf on schemes over `S` to the degree-`p`
cohomology of its associated additive sheaf over `U` for the standard topology
`τ`. -/
noncomputable def standardCohomologyFunctor
    (S : Scheme.{u}) (τ : StandardTopology) (U : Over S) (p : ℕ)
    [HasSheafify (τ.overTopology S) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf (τ.overTopology S) AddCommGrpCat.{u})] :
    PresheafOfModules.{u} (ringPresheaf S.overStructurePresheaf) ⥤
      AddCommGrpCat.{u} :=
  PresheafOfModules.toPresheaf (ringPresheaf S.overStructurePresheaf) ⋙
    presheafToSheaf (τ.overTopology S) AddCommGrpCat.{u} ⋙
      Sheaf.cohomologyPresheafFunctor (τ.overTopology S) p ⋙
        (CategoryTheory.evaluation (Over S)ᵒᵖ AddCommGrpCat.{u}).obj (op U)

/-- The degree-`p` cohomology over `U` of the additive sheaf associated to a
module presheaf on the standard `τ`-site over `S`. -/
abbrev standardCohomology
    {S : Scheme.{u}}
    (ℱ : PresheafOfModules.{u} (ringPresheaf S.overStructurePresheaf))
    (τ : StandardTopology) (U : Over S) (p : ℕ)
    [HasSheafify (τ.overTopology S) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf (τ.overTopology S) AddCommGrpCat.{u})] :
    AddCommGrpCat.{u} :=
  (standardCohomologyFunctor S τ U p).obj ℱ

namespace IsParasitic

end IsParasitic

namespace IsParasiticOne

end IsParasiticOne

end PresheafOfModules
