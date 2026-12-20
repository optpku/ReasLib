/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization
public import ReasLib.CategoryTheory.Sites.QuasiCompact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Čech presentations by localized structure modules

A covering family `Uᵢ ⟶ U` determines an augmented Čech short complex of localized
structure modules.  The maps are explicit coproduct maps built from
`Localization.structureModuleMap`; exactness is stated separately from the construction so that
the same data can be reused independently of the covering hypothesis.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe z w v u

namespace SheafOfModules.Localization.Cech

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [HasPullbacks C]
variable (R : Sheaf J RingCat.{w})
variable [∀ U : C, (restriction R U : SheafOfModules.{w} R ⥤
  SheafOfModules.{w} (R.over U)).IsRightAdjoint]

/-- The component of the Čech differential associated to a pair of covering arrows. -/
noncomputable def differentialComponent {I : Type z} {U : C}
    (Uᵢ : I → C) (π : ∀ i, Uᵢ i ⟶ U) [HasCoproductsOfShape I (SheafOfModules.{w} R)]
    (p : I × I) :
    structureModule R (Limits.pullback (π p.1) (π p.2)) ⟶
      (∐ fun i ↦ structureModule R (Uᵢ i)) :=
  structureModuleMap R (Limits.pullback.fst (π p.1) (π p.2)) ≫
      Sigma.ι (fun i ↦ structureModule R (Uᵢ i)) p.1 -
    structureModuleMap R (Limits.pullback.snd (π p.1) (π p.2)) ≫
      Sigma.ι (fun i ↦ structureModule R (Uᵢ i)) p.2

/-- The first differential in the augmented Čech complex of a family `Uᵢ ⟶ U`. -/
@[stacks 0934 "Čech differential"]
noncomputable def differential {I : Type z} {U : C}
    (Uᵢ : I → C) (π : ∀ i, Uᵢ i ⟶ U)
    [HasCoproductsOfShape I (SheafOfModules.{w} R)]
    [HasCoproductsOfShape (I × I) (SheafOfModules.{w} R)] :
    (∐ fun p : I × I ↦ structureModule R (Limits.pullback (π p.1) (π p.2))) ⟶
      (∐ fun i ↦ structureModule R (Uᵢ i)) :=
  Sigma.desc (differentialComponent R Uᵢ π)

/-- The augmentation in the Čech complex of a family `Uᵢ ⟶ U`. -/
@[stacks 0934 "Čech augmentation"]
noncomputable def augmentation {I : Type z} {U : C}
    (Uᵢ : I → C) (π : ∀ i, Uᵢ i ⟶ U)
    [HasCoproductsOfShape I (SheafOfModules.{w} R)] :
    (∐ fun i ↦ structureModule R (Uᵢ i)) ⟶ structureModule R U :=
  Sigma.desc fun i ↦ structureModuleMap R (π i)

end SheafOfModules.Localization.Cech

namespace SheafOfModules.Localization.Cech

variable {C : Type u} [Category.{v} C] {K : Coverage C} [HasPullbacks C]
variable (R : Sheaf K.toGrothendieck RingCat.{w})
variable [∀ U : C, (restriction R U : SheafOfModules.{w} R ⥤
  SheafOfModules.{w} (R.over U)).IsRightAdjoint]

end SheafOfModules.Localization.Cech

namespace CategoryTheory.Coverage.QuasiCompactObject

variable {C : Type u} [Category.{v} C] {K : Coverage C} [HasPullbacks C]

end CategoryTheory.Coverage.QuasiCompactObject
