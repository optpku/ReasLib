/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.CategoryTheory.Functor.Derived.Model
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening.IdealMultiple
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening.Lift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Obstruction class of a module map on a first-order thickening

On a same-site first-order thickening π : 𝒪' ⟶ 𝒪, an 𝒪-linear map φ : i^* ℱ' ⟶ i^* 𝒢'
determines a connecting class in Ext⁽1⁾(Li^* ℱ', ℐ 𝒢'). The class is the derived-adjunction
mate of the unit-sequence connecting map applied to the 𝒪'-adjoint of φ.
-/

@[expose] public section

open CategoryTheory
open ComplexShape
open DerivedCategory
open RingedSite.Hom
open SheafOfModules.RingedSite
open scoped DerivedExt

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.FirstOrderThickening

-- Local instance justification (defeq pin): `moduleCat_hasDerivedCategory` is reducible to `HasDerivedCategory.standard` and is not global; `ModuleDerived`, `singleFunctor`, and `moduleDerivedAdjunction` must share that same derived-category instance.

-- Local instance justification (defeq pin): the commutative-sheaf presentation uses the same standard derived-category owner, exposed through the site-level spelling.

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [UnivLE.{max u v, max u v}]
variable {𝒪' 𝒪 : Sheaf J CommRingCat.{max u v}} (π : 𝒪' ⟶ 𝒪)
variable [IsFirstOrderThickening π]
variable [(SheafOfModules.restrictScalars (Sheaf.ringSheafOfCommMap π)).IsRightAdjoint]

variable (F' G' : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪')
variable (φ : (SheafOfModules.ChangeOfRings.extendScalars (Sheaf.ringSheafOfCommMap π)).obj F' ⟶
    (SheafOfModules.ChangeOfRings.extendScalars (Sheaf.ringSheafOfCommMap π)).obj G')

/-- The 𝒪'-adjoint of φ, as the composite of the unit of ℱ' with i_* φ. -/
def adjointHom :
    F' ⟶ (restrictionAlong π).obj
      ((SheafOfModules.ChangeOfRings.extendScalars (Sheaf.ringSheafOfCommMap π)).obj G') :=
  extendRestrictUnit π F' ≫ (restrictionAlong π).map φ

variable {π}

end SheafOfModules.RingedSite.FirstOrderThickening
