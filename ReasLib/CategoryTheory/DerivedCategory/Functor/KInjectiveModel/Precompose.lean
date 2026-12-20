/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import Mathlib.Algebra.Homology.QuasiIso

/-! # Exact precomposition with the required acyclicity of the actual source models -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe κA κB uA vA uB vB uC vC wA wB wC
namespace CategoryTheory.Functor.KInjectiveModel
variable {A : Type uA} [Category.{vA} A] [Abelian A] [IsGrothendieckAbelian.{κA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [IsGrothendieckAbelian.{κB} B]
variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]
variable [HasDerivedCategory.{wC} C]
variable (U : A ⥤ B) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
variable (V : B ⥤ C) [V.Additive]
variable (hAcyclic : ∀ K : CochainComplex A ℤ,
  QuasiIso ((V.mapHomologicalComplex (ComplexShape.up ℤ)).map
    ((CochainComplex.KInjectiveResolution.Construction.augmentation.{κB} B).app
      ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.KInjectiveResolution.Construction.replacement.{κA} A).obj K)))))

/-- The acyclicity input applies to one specified augmentation, whose localization retains
its actual forward map and formal inverse. -/
def precomposeModelAugmentationIso (K : CochainComplex A ℤ) :=
  Localization.isoOfHom (DerivedCategory.Q (C := C))
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    ((V.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((CochainComplex.KInjectiveResolution.Construction.augmentation.{κB} B).app
        ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((CochainComplex.KInjectiveResolution.Construction.replacement.{κA} A).obj K))))
    (hAcyclic K)

end CategoryTheory.Functor.KInjectiveModel
