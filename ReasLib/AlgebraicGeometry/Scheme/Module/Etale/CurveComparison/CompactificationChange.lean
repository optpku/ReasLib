/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.EtaleRootsPullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NormalizedYonedaTrace
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Étale pullback for a change of compactification

The abbreviation `ActualCompactificationChange.pullbackFunctor` gives pullback
of sheaves of abelian groups on the small étale sites along a morphism
`f : D ⟶ C`. It is the inverse-image functor induced by base change of étale
schemes along `f`.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace ActualCompactificationChange
variable {U C D : Scheme.{u}}
variable (j : U ⟶ C) (j' : U ⟶ D) (f : D ⟶ C)
variable [IsOpenImmersion j] [IsOpenImmersion j']
variable (hcart : IsPullback (𝟙 U) j' j f)

variable [HasSheafify C.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify D.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (etaleRestriction j).op.HasLeftKanExtension F]
variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (etaleRestriction j').op.HasLeftKanExtension F]
variable [∀ F : C.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (smallEtalePullback f).op.HasLeftKanExtension F]

abbrev pullbackFunctor := (smallEtalePullback f).sheafPullback AddCommGrpCat.{u + 1}
  C.smallEtaleTopology D.smallEtaleTopology

variable [HasExt.{u + 1} (Sheaf C.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [HasExt.{u + 1} (Sheaf D.smallEtaleTopology AddCommGrpCat.{u + 1})]

variable [hproper : IsProper f]

end ActualCompactificationChange
