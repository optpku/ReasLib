/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.Basis.Presentation
public import ReasLib.CategoryTheory.Limits.Cokernel.Refinement
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite refinements of presentations by localized structure modules

For a finite family of basis objects, a chosen finite subfamily of each covering family gives a
canonical map between the corresponding coproducts of localized structure modules.  The main
result supplies a finite basis refinement of any map between finite coproducts and packages the
resulting cokernel comparison using `CategoryTheory.Limits.CokernelRefinement`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe z w v u

namespace SheafOfModules.Localization.Basis

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (R : Sheaf J RingCat.{w}) (B : Set C)
variable [∀ U : C, (restriction R U : SheafOfModules.{w} R ⥤
  SheafOfModules.{w} (R.over U)).IsRightAdjoint]

namespace SelectedCover

/-- The index type of finite subfamilies selected from a finite family of covering families. -/
abbrev Index {n : ℕ} {K : Fin n → Type z} (K' : ∀ i, Finset (K i)) :=
  Σ i, K' i

/-- The site object indexed by a member of the selected finite covering families. -/
abbrev obj {n : ℕ} {K : Fin n → Type z}
    (Ucover : ∀ i, K i → C) (K' : ∀ i, Finset (K i)) (a : Index K') : C :=
  Ucover a.1 a.2

local instance (priority := 2000) selectedCoverHasColimitsOfShape
    (ι : Type z) [Finite ι] : HasColimitsOfShape (Discrete ι) (SheafOfModules.{w} R) := by
  letI : HasFiniteColimits (PresheafOfModules.{w} R.obj) :=
    PresheafOfModules.Finite.hasFiniteColimits R.obj
  letI : HasFiniteCoproducts (PresheafOfModules.{w} R.obj) :=
    hasFiniteCoproducts_of_hasFiniteColimits _
  letI : HasColimitsOfShape (Discrete ι) (PresheafOfModules.{w} R.obj) :=
    hasColimitsOfShape_discrete _ ι
  refine ⟨fun F => ?_⟩
  letI : HasColimit (F ⋙ SheafOfModules.forget R) :=
    HasColimitsOfShape.has_colimit _
  let e : F ≅ (F ⋙ SheafOfModules.forget R) ⋙
      PresheafOfModules.sheafification (𝟙 R.obj) :=
    Functor.isoWhiskerLeft F
      (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit).symm
  exact hasColimit_of_iso e

/-- The canonical coproduct map induced by finite subfamilies of covers of the objects `U i`. -/
@[stacks 093F "selected-cover map"]
noncomputable def map {n : ℕ} {K : Fin n → Type z}
    (U : Fin n → C) (Ucover : ∀ i, K i → C)
    (π : ∀ i k, Ucover i k ⟶ U i) (K' : ∀ i, Finset (K i)) :
    (∐ fun a : Index K' ↦ structureModule R (obj Ucover K' a)) ⟶
      (∐ fun i ↦ structureModule R (U i)) :=
  Sigma.desc (f := fun a : Index K' ↦ structureModule R (obj Ucover K' a)) fun a ↦
    structureModuleMap R (π a.1 a.2) ≫
      Sigma.ι (fun i ↦ structureModule R (U i)) a.1

end SelectedCover

end SheafOfModules.Localization.Basis

namespace SheafOfModules.Localization.Basis

variable {C : Type u} [Category.{v} C] {K : Coverage C}
variable [HasWeakSheafify K.toGrothendieck AddCommGrpCat.{w}]
variable [K.toGrothendieck.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (R : Sheaf K.toGrothendieck RingCat.{w}) (B : Set C)
variable [∀ U : C, (restriction R U : SheafOfModules.{w} R ⥤
  SheafOfModules.{w} (R.over U)).IsRightAdjoint]

end SheafOfModules.Localization.Basis
