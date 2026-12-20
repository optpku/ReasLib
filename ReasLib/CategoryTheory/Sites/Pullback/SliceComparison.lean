/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.CategoryTheory.Functor.KanExtension.OverIndex
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Restriction

/-!
# Sheaf pullback and restriction to slice sites

For a continuous functor `F` between sites and an object `V` of its source,
`sheafPullbackSliceIso` compares two sheaves on the slice site over `F.obj V`.
It identifies the restriction of the inverse image with the inverse image of
the restriction to the slice over `V`, taken along the induced functor on slices.

Under the stated hypotheses, the comparison uses the pointwise left Kan extension
description of inverse image and the compatibility of sheafification with restriction.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe u v u' v' w z
namespace CategoryTheory.Functor
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable (F : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [F.IsContinuous J K] [HasBinaryProducts C] [HasBinaryProducts D]
variable [PreservesLimitsOfShape (Discrete WalkingPair) F]
variable (A : Type w) [Category.{z} A] (V : C)
variable [HasWeakSheafify J A] [HasWeakSheafify K A]
variable [HasWeakSheafify (J.over V) A] [HasWeakSheafify (K.over (F.obj V)) A]
variable [(Over.post F).IsContinuous (J.over V) (K.over (F.obj V))]
variable [∀ P : Cᵒᵖ ⥤ A, F.op.HasLeftKanExtension P]
variable [∀ P : Cᵒᵖ ⥤ A, F.op.HasPointwiseLeftKanExtension P]
variable [∀ P : (Over V)ᵒᵖ ⥤ A, (Over.post F).op.HasLeftKanExtension P]
variable [∀ P : (Over V)ᵒᵖ ⥤ A, (Over.post F).op.HasPointwiseLeftKanExtension P]
variable [∀ P : (Over (F.obj V))ᵒᵖ ⥤ A,
    (Over.forget (F.obj V)).op.HasPointwiseRightKanExtension P]

/-- Sheaf inverse image commutes with restriction to a slice through actual Kan maps. -/
def sheafPullbackSliceIso (P : Sheaf J A) :
    ((F.sheafPullback A J K).obj P).over (F.obj V) ≅
      ((Over.post F).sheafPullback A (J.over V) (K.over (F.obj V))).obj (P.over V) := by
  let Q := P.obj
  let e := overKanIso F V Q
  exact ((K.overPullback A (F.obj V)).mapIso
      ((sheafPullbackConstruction.sheafPullbackIso F A J K).app P)) ≪≫
    ((Over.forget (F.obj V)).pushforwardContinuousSheafificationCompatibility
      A (K.over (F.obj V)) K).symm.app (F.op.leftKanExtension Q) ≪≫
    (presheafToSheaf (K.over (F.obj V)) A).mapIso e.symm ≪≫
    ((sheafPullbackConstruction.sheafPullbackIso (Over.post F) A (J.over V) (K.over (F.obj V))).app (P.over V)).symm

end CategoryTheory.Functor
