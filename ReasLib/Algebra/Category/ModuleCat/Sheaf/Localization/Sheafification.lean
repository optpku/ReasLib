/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Over
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module sheafification and restriction to a slice site

For an arbitrary sheaf of rings, restriction to a slice site commutes with sheafification of
module presheaves.  The non-Prop comparison data comes from Mathlib's compatibility between
continuous pushforward and additive sheafification.  Scalar compatibility and naturality are
isolated as theorem fields.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z

namespace SheafOfModules.Localization.ModuleSheafification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{w}) (U : C)
variable [HasWeakSheafify J AddCommGrpCat.{z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
variable [HasWeakSheafify (J.over U) AddCommGrpCat.{z}]
variable [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{z}]
variable [UnivLE.{max u v, z}]

/-- The additive-sheaf isomorphism underlying compatibility of module sheafification with
restriction to `C / U`, oriented from ambient sheafification to slice sheafification. -/
noncomputable def overAddIso (P : PresheafOfModules.{z} R.obj) :
    (SheafOfModules.toSheaf (R.over U)).obj
        (((PresheafOfModules.sheafification (R₀ := R.obj) (𝟙 R.obj)).obj P).over U) ≅
      (SheafOfModules.toSheaf (R.over U)).obj
        ((PresheafOfModules.sheafification
          (R₀ := (R.over U).obj) (𝟙 (R.over U).obj)).obj (P.over U)) :=
  (((Over.forget U).pushforwardContinuousSheafificationCompatibility
    AddCommGrpCat.{z} (J.over U) J).app P.presheaf).symm

/-- The component of `overAddIso` at an object of the slice site. -/
noncomputable def overAddAppIso
    (P : PresheafOfModules.{z} R.obj) (X : (Over U)ᵒᵖ) :
    (forget₂ (ModuleCat ((R.over U).obj.obj X)) Ab).obj
        ((((PresheafOfModules.sheafification (R₀ := R.obj) (𝟙 R.obj)).obj P).over U).val.obj X) ≅
      (forget₂ (ModuleCat ((R.over U).obj.obj X)) Ab).obj
        (((PresheafOfModules.sheafification
          (R₀ := (R.over U).obj) (𝟙 (R.over U).obj)).obj (P.over U)).val.obj X) :=
  ((CategoryTheory.evaluation (Over U)ᵒᵖ AddCommGrpCat.{z}).obj X).mapIso
    ((sheafToPresheaf (J.over U) AddCommGrpCat.{z}).mapIso (overAddIso R U P))

end SheafOfModules.Localization.ModuleSheafification
