/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Construction
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived

/-! # Canonical unbounded right-derived functors from specified K-injective models

The model complex and augmentation are constructed by the small object argument. Localization
retains their actual maps, and every universal extension map is explicitly supplied before
its factorization and uniqueness laws.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe w uC vC uD vD wC wD
namespace CategoryTheory.Functor.KInjectiveModel
variable {C : Type uC} [Category.{vC} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive]

/-- The given additive functor applied degreewise, before resolving the input. -/
def ordinaryCochain :
    CochainComplex C ℤ ⥤ DerivedCategory D :=
  F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

/-- The actual cochain functor evaluates the additive functor on its specified K-injective replacement. -/
def cochain  :
    CochainComplex C ℤ ⥤ DerivedCategory D :=
  (CochainComplex.KInjectiveResolution.Construction.replacement.{w} C) ⋙ ordinaryCochain F

/-- Formal localization of the actual original-input augmentation. -/
def inputAugmentationIso  (A : CochainComplex C ℤ) :
    DerivedCategory.Q.obj A ≅ DerivedCategory.Q.obj (((CochainComplex.KInjectiveResolution.Construction.replacement.{w} C)).obj A) :=
  Localization.isoOfHom (DerivedCategory.Q (C := C))
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (((CochainComplex.KInjectiveResolution.Construction.augmentation.{w} C)).app A)
    (CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso C A)

section ExactPostcomposition

universe uE vE wE
variable {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
variable (G : D ⥤ E) [G.Additive]
variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]

end ExactPostcomposition

end CategoryTheory.Functor.KInjectiveModel
