/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Homology
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.CommSq
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Extension.Compatible

/-!
# Obstruction class of a map of mixed-scalar extensions on a first-order thickening

On a same-site first-order thickening π : 𝒪' ⟶ 𝒪, a pair of mixed-scalar extensions together
with maps of the endpoint 𝒪-modules whose infinitesimal-map square commutes determines a
canonical class in Ext ℱ ℒ 1, realized as the Ext¹ class of the 𝒪-module extension whose
middle term is the scalar extension along π of the middle homology of 𝒦 ⟶ ℱ' ⊞ 𝒢' ⟶ 𝒢.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Preadditive
open CategoryTheory.Abelian (Ext)
open SheafOfModules.RingedSite

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.FirstOrderThickening

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪' 𝒪 : Sheaf J CommRingCat.{max u v}} {π : 𝒪' ⟶ 𝒪}
variable [hπ : IsFirstOrderThickening π]

variable [(SheafOfModules.restrictScalars (ringSheafMap π)).IsRightAdjoint]

variable [HasExt (ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)]

namespace Extension

end Extension

end SheafOfModules.RingedSite.FirstOrderThickening
