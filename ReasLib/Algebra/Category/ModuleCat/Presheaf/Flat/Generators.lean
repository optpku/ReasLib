/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Flat.Localization
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat generators for module presheaves and sheaves

This leaf separates two useful abstraction levels.  `EnoughFlatObjects` is the compact interface
used by homological algebra.  The more concrete theorems exhibit coproducts of localized
structure modules when the corresponding lower-shriek infrastructure is available.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ObjectProperty

noncomputable section

universe u v

namespace PresheafOfModules

section FlatCovers

variable {C : Type u} [Category.{v} C]
variable {𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v}}

end FlatCovers

section LocalizedGenerators

variable {C : Type u} [Category.{u} C]
variable {𝒪 : Cᵒᵖ ⥤ CommRingCat.{u}}

end LocalizedGenerators

end PresheafOfModules

namespace SheafOfModules.RingedSite

section FlatCovers

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

end FlatCovers

section LocalizedGenerators

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable [∀ U : C,
  (SheafOfModules.Localization.restriction (ringSheaf J 𝒪) U).IsRightAdjoint]

/-- The object property of being a coproduct of localized structure modules `j![𝒪, U]`. -/
@[stacks 05NI "localized generator coproducts"]
def localizedGeneratorCoproducts
    (𝒪 : Sheaf J CommRingCat.{max u v})
    [∀ U : C, (SheafOfModules.Localization.restriction (ringSheaf J 𝒪) U).IsRightAdjoint] :
    ObjectProperty (ringedSiteModuleCategory J 𝒪) :=
  fun ℱ ↦ ∃ (I : Type (max u v)) (U : I → C),
    Nonempty (ℱ ≅ ∐ fun i ↦ localizedStructureModuleExtensionByZero 𝒪 (U i))

end LocalizedGenerators

end SheafOfModules.RingedSite
