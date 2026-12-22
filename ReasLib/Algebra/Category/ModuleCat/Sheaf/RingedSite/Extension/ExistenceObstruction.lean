/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FreeFlatCover.Construction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Definition
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Existence obstructions for extensions on a first-order thickening

A prescribed infinitesimal map determines an Ext² class by a flat cover,
an injective embedding, and descent of the resulting quotient extension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian (Ext)

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.FirstOrderThickening.ModuleExtension

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable {𝒪' 𝒪 : Sheaf J CommRingCat.{max u v}} (π : 𝒪' ⟶ 𝒪)
variable [hπ : IsFirstOrderThickening π]
variable [HasFunctorialInjectives (ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)]
variable [(SheafOfModules.restrictScalars (Sheaf.ringSheafOfCommMap π)).IsRightAdjoint]
variable [SheafOfModules.Localization.HasLowerShriek.{max u v} (Sheaf.ringSheafOfComm 𝒪')]

-- Concrete public data may depend on private proof certificates. This compiler
-- compatibility option keeps those certificates out of the reusable API.
set_option backward.privateInPublic true

namespace ExistenceObstructionConstruction

/-- The kernel sequence of the canonical free flat cover of a restricted module. -/
private def flatCoverKernelSequence
    (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :=
  ShortComplex.kernelSequence (FreeFlatCover.πApp ((restrictionAlong π).obj F))

/-- The cokernel sequence of the chosen injective embedding. -/
private def injectiveCokernelSequence
    (K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :=
  ShortComplex.cokernelSequence (HasFunctorialInjectives.ι.app K)

end ExistenceObstructionConstruction

variable [HasExt.{w} (ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)]

end SheafOfModules.RingedSite.FirstOrderThickening.ModuleExtension
