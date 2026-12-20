/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.HomDerivedExt
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.MappedResolutionComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.AmbientSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.Composition

/-!
# Additive sections and change of coefficients on the small étale site

This module defines the functor that forgets the module structure of an étale
sheaf and the additive global sections functor, given by evaluation at the
identity étale object. The constant integer sheaf corepresents these sections,
providing the input for an Ext description of their derived functors.
The module also gives the isomorphism comparing the underlying abelian group
of a cochain complex's homology with the homology after forgetting coefficients.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite ComplexShape
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace ActualSiteExt
variable (Y : Scheme.{u}) (Λ : Type (u + 1)) [CommRing Λ]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [Y.smallEtaleTopology.HasSheafCompose
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})]

/-- The actual underlying additive sheaf functor. -/
abbrev moduleForget := sheafCompose Y.smallEtaleTopology
  (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})

/-- Evaluation of additive sheaves on the identity étale object. -/
def abSections : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1} :=
  sheafToPresheaf _ _ ⋙ (CategoryTheory.evaluation _ AddCommGrpCat.{u + 1}).obj (op (AlgebraicGeometry.Scheme.Etale.globalEtale Y))

/-- The actual constant integer sheaf that corepresents global additive sections. -/
abbrev integerSheaf : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))

variable [EnoughInjectives (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [EnoughInjectives (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))]

/-- Forgetting module coefficients commutes with homology through its exact functor comparison. -/
def forgetHomologyIso (K : CochainComplex (ModuleCat.{u + 1} Λ) ℕ) (n : ℕ) :
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj (K.homology n) ≅
      (((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).mapHomologicalComplex (up ℕ)).obj K).homology n :=
  (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).mapIso
      ((HomologicalComplex.homologyFunctorIso _ (up ℕ) n).app K) ≪≫
    ((K.sc n).mapHomologyIso (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).symm ≪≫
    ((HomologicalComplex.homologyFunctorIso _ (up ℕ) n).app
      (((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).mapHomologicalComplex (up ℕ)).obj K)).symm

end ActualSiteExt
