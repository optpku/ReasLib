/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.TotalRightDerived
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Composition of right-derived functors on specified acyclic models

The first additive functor need not be exact. The hypothesis identifies the actual
augmentation whose image under the second functor is a quasi-isomorphism. Its formal
localization inverse supplies the reverse comparison.
-/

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
variable (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]
variable (hAcyclic : ∀ K : CochainComplex A ℤ,
  QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
    ((CochainComplex.KInjectiveResolution.Construction.augmentation.{κB} B).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.KInjectiveResolution.Construction.replacement.{κA} A).obj K)))))

end CategoryTheory.Functor.KInjectiveModel
