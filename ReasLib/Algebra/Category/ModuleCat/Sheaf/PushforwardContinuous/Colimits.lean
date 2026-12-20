/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# Colimits under continuous and cocontinuous module restriction

The comparison uses the actual additive sheafification comparison.  In particular the
`desc` below is constructed before registering preservation; no inverse is selected from
an admitted preservation or adjointness assertion.  The coefficient map need not be an iso.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uC vC uD vD uR uM w w'

namespace SheafOfModules.ContinuousColimits

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (G : C ⥤ D) [G.IsContinuous J K] [G.IsCocontinuous J K]
  [∀ P : Cᵒᵖ ⥤ AddCommGrpCat.{uM}, G.op.HasPointwiseRightKanExtension P]
  [HasWeakSheafify J AddCommGrpCat.{uM}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{uM}]
  [HasWeakSheafify K AddCommGrpCat.{uM}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{uM}]
  {R : Sheaf K RingCat.{uR}} {S : Sheaf J RingCat.{uR}}
  (φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{uR} J K).obj R)

/-- Ambient sheafification followed by restriction, compared with sheafification after
restriction. Both additive maps are supplied by `CoverLifting`. -/
def additiveIso (P : PresheafOfModules.{uM} R.obj) :
    (toSheaf S).obj ((pushforward φ).obj
      ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P)) ≅
    (toSheaf S).obj ((PresheafOfModules.sheafification (𝟙 S.obj)).obj
      ((PresheafOfModules.pushforward φ.hom).obj P)) :=
  ((G.pushforwardContinuousSheafificationCompatibility
    AddCommGrpCat.{uM} J K).app P.presheaf).symm

/-- Evaluation of the additive comparison. -/
def additiveAppIso (P : PresheafOfModules.{uM} R.obj) (X : Cᵒᵖ) :=
  ((CategoryTheory.evaluation Cᵒᵖ AddCommGrpCat.{uM}).obj X).mapIso
    ((sheafToPresheaf J AddCommGrpCat.{uM}).mapIso (additiveIso G φ P))

section Colimits

variable {I : Type w} [Category.{w'} I]
  [HasColimitsOfShape I AddCommGrpCat.{uM}]

/-- Pointwise presheaf colimit descent. This is independent of sheafification and
uses only the implemented restriction-of-scalars colimit construction. -/
def presheafIsColimit {H : I ⥤ PresheafOfModules.{uM} R.obj}
    {c : Cocone H} (hc : IsColimit c) :
    IsColimit ((PresheafOfModules.pushforward φ.hom).mapCocone c) := by
  letI : ∀ {X Y : Dᵒᵖ} (f : X ⟶ Y), PreservesColimit
      (H ⋙ PresheafOfModules.evaluation R.obj Y)
      (ModuleCat.restrictScalars.{uM} (R.obj.map f).hom) := by
    intro X Y f
    exact @ModuleCat.preservesColimit_restrictScalars
      _ _ _ _ (R.obj.map f).hom I inferInstance
      (H ⋙ PresheafOfModules.evaluation R.obj Y) inferInstance
  letI : ∀ {X Y : Cᵒᵖ} (f : X ⟶ Y), PreservesColimit
      ((H ⋙ PresheafOfModules.pushforward φ.hom) ⋙
        PresheafOfModules.evaluation S.obj Y)
      (ModuleCat.restrictScalars.{uM} (S.obj.map f).hom) := by
    intro X Y f
    exact @ModuleCat.preservesColimit_restrictScalars
      _ _ _ _ (S.obj.map f).hom I inferInstance
      ((H ⋙ PresheafOfModules.pushforward φ.hom) ⋙
        PresheafOfModules.evaluation S.obj Y) inferInstance
  apply PresheafOfModules.evaluationJointlyReflectsColimits
    (H ⋙ PresheafOfModules.pushforward φ.hom)
    ((PresheafOfModules.pushforward φ.hom).mapCocone c)
  intro X
  let h₁ : IsColimit
      ((PresheafOfModules.evaluation R.obj (G.op.obj X)).mapCocone c) :=
    isColimitOfPreserves
      (PresheafOfModules.evaluation R.obj (G.op.obj X)) hc
  let h₂ : IsColimit
      ((PresheafOfModules.evaluation S.obj X).mapCocone
        ((PresheafOfModules.pushforward φ.hom).mapCocone c)) :=
    let h₂pres : PreservesColimit
        (H ⋙ PresheafOfModules.evaluation R.obj (G.op.obj X))
        (ModuleCat.restrictScalars.{uM} (φ.hom.app X).hom) :=
      @ModuleCat.preservesColimit_restrictScalars
        (S.obj.obj X) (R.obj.obj (G.op.obj X)) _ _ (φ.hom.app X).hom I inferInstance
        (H ⋙ PresheafOfModules.evaluation R.obj (G.op.obj X)) inferInstance
    (h₂pres.preserves h₁).some
  exact h₂

end Colimits

end SheafOfModules.ContinuousColimits
