/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.LocalProperties
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.Naturality
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Precomposition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Comparison
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Fibered.Pushforward
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift
public import ReasLib.CategoryTheory.Sites.Sheafification.Map
public import ReasLib.CategoryTheory.Fibered.Pushforward.Unit.Naturality.Map
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import ReasLib.CategoryTheory.Sites.Precoverage.Continuous

/-!
# Choice coherence for the direct inverse-image morphism construction

This file records that changing the stackification quasi-inverse preserves the direct Hom
comparison and supplies the usual laws for its canonical choice isomorphism.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Bicategory Limits
open scoped Bicategory

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace StackOver.InverseImage.mapHom

variable {u : C ⥤ D}
variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]
variable [u.IsContinuous J K]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem inverseChoiceCounitApp
    {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B}
    (e e' : Functor.QuasiInverse F) (X : B) :
    F.map ((e.inverseIso e').hom.app X) ≫ e'.counitIso.hom.app X =
      e.counitIso.hom.app X := by
  have h : (e.inverseIso e').hom.app X =
      (Equivalence.adjointifyη e'.unitIso e'.counitIso).hom.app (e.inverse.obj X) ≫
        e'.inverse.map (e.counitIso.hom.app X) := by
    dsimp [Functor.QuasiInverse.inverseIso, Iso.isoInverseOfIsoFunctor, Iso.isoCompInverse,
      Functor.QuasiInverse.adjointifyUnit, Equivalence.mk]
    simp only [Category.id_comp, Category.comp_id]
  rw [h, F.map_comp, Category.assoc]
  have hε := e'.counitIso.hom.naturality (e.counitIso.hom.app X)
  dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at hε
  rw [hε, ← Category.assoc, Equivalence.adjointify_η_ε, Category.id_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem liftChoiceComparison
    {A B E : Type*} [Category* A] [Category* B] [Category* E] {F : A ⥤ B}
    (e e' : Functor.QuasiInverse F) (G : E ⥤ B) :
    Functor.isoWhiskerRight (Functor.QuasiInverse.liftFunctor.choiceIso e e' G) F ≪≫
        Functor.QuasiInverse.liftFunctor.comparisonIso e' G =
      Functor.QuasiInverse.liftFunctor.comparisonIso e G := by
  ext X
  dsimp [Functor.QuasiInverse.liftFunctor.choiceIso,
    Functor.QuasiInverse.liftFunctor.choiceNatIso,
    Functor.QuasiInverse.liftFunctor.comparisonIso,
    Functor.QuasiInverse.liftFunctor.comparisonNatIso, Functor.QuasiInverse.liftFunctor,
    Equivalence.congrRight, Functor.isoWhiskerRight, Functor.whiskeringRight,
    Functor.QuasiInverse.adjointifyUnit, Equivalence.mk]
  simpa only [Category.id_comp, Category.comp_id] using
    inverseChoiceCounitApp e e' (G.obj X)

private theorem liftChoiceRefl
    {A B E : Type*} [Category* A] [Category* B] [Category* E] {F : A ⥤ B}
    (e : Functor.QuasiInverse F) (G : E ⥤ B) :
    Functor.QuasiInverse.liftFunctor.choiceIso e e G =
      Iso.refl ((e.liftFunctor E).obj G) := by
  ext X
  apply e.adjointifyUnit.fullyFaithfulFunctor.map_injective
  apply (cancel_mono (e.counitIso.hom.app (G.obj X))).1
  change F.map ((e.inverseIso e).hom.app (G.obj X)) ≫ _ = F.map (𝟙 _) ≫ _
  rw [inverseChoiceCounitApp, F.map_id, Category.id_comp]

private theorem liftChoiceSymm
    {A B E : Type*} [Category* A] [Category* B] [Category* E] {F : A ⥤ B}
    (e e' : Functor.QuasiInverse F) (G : E ⥤ B) :
    (Functor.QuasiInverse.liftFunctor.choiceIso e e' G).symm =
      Functor.QuasiInverse.liftFunctor.choiceIso e' e G := by
  ext X
  apply e.adjointifyUnit.fullyFaithfulFunctor.map_injective
  apply (cancel_mono (e.counitIso.hom.app (G.obj X))).1
  change F.map ((e.inverseIso e').inv.app (G.obj X)) ≫ _ =
    F.map ((e'.inverseIso e).hom.app (G.obj X)) ≫ _
  rw [inverseChoiceCounitApp, ← inverseChoiceCounitApp e e' (G.obj X),
    ← Category.assoc, ← F.map_comp, Iso.inv_hom_id_app, F.map_id, Category.id_comp]

private theorem liftChoiceTrans
    {A B E : Type*} [Category* A] [Category* B] [Category* E] {F : A ⥤ B}
    (e e' e'' : Functor.QuasiInverse F) (G : E ⥤ B) :
    Functor.QuasiInverse.liftFunctor.choiceIso e e' G ≪≫
        Functor.QuasiInverse.liftFunctor.choiceIso e' e'' G =
      Functor.QuasiInverse.liftFunctor.choiceIso e e'' G := by
  ext X
  apply e.adjointifyUnit.fullyFaithfulFunctor.map_injective
  apply (cancel_mono (e''.counitIso.hom.app (G.obj X))).1
  change F.map ((e.inverseIso e').hom.app (G.obj X) ≫
      (e'.inverseIso e'').hom.app (G.obj X)) ≫ _ =
    F.map ((e.inverseIso e'').hom.app (G.obj X)) ≫ _
  rw [F.map_comp, Category.assoc, inverseChoiceCounitApp,
    inverseChoiceCounitApp, inverseChoiceCounitApp]

private theorem whiskerLeftComparison
    {A B E T : Type*} [Category* A] [Category* B] [Category* E] [Category* T]
    (L : E ⥤ A) {F G : A ⥤ B} {R : B ⥤ T} {M : A ⥤ T}
    (α : F ≅ G) (β : G ⋙ R ≅ M) (γ : F ⋙ R ≅ M)
    (h : Functor.isoWhiskerRight α R ≪≫ β = γ) :
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft L α) R ≪≫
        (Functor.associator L G R ≪≫ Functor.isoWhiskerLeft L β) =
      Functor.associator L F R ≪≫ Functor.isoWhiskerLeft L γ := by
  rw [Functor.isoWhiskerRight_left]
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]
  rw [← Functor.isoWhiskerLeft_trans, h]

end StackOver.InverseImage.mapHom

end CategoryTheory
