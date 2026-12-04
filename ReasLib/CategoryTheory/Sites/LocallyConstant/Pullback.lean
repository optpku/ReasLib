/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Basic
public import ReasLib.CategoryTheory.Sites.Pullback.SliceComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Locally constant sheaves and inverse image

This module re-exports the description of locally constant sheaves by coverings on
slice sites over which they become constant. It also exports the comparison
isomorphism between restricting a sheaf's inverse image to a slice and taking the
inverse image of the restricted sheaf along the induced functor on slices.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe u v u' v' w z
namespace CategoryTheory.Functor
variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
variable (F : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [F.IsContinuous J K] [HasBinaryProducts C] [HasBinaryProducts D] [HasPullbacks D]
variable [PreservesLimitsOfShape (Discrete WalkingPair) F]
variable (A : Type w) [Category.{z} A]
variable [HasWeakSheafify J A] [HasWeakSheafify K A]
variable [∀ V : C, HasWeakSheafify (J.over V) A]
variable [∀ U : D, HasWeakSheafify (K.over U) A]
variable [∀ V : C, (Over.post F).IsContinuous (J.over V) (K.over (F.obj V))]
variable [∀ Q : Cᵒᵖ ⥤ A, F.op.HasLeftKanExtension Q]
variable [∀ Q : Cᵒᵖ ⥤ A, F.op.HasPointwiseLeftKanExtension Q]
variable [∀ V : C, ∀ Q : (Over V)ᵒᵖ ⥤ A, (Over.post F).op.HasLeftKanExtension Q]
variable [∀ V : C, ∀ Q : (Over V)ᵒᵖ ⥤ A, (Over.post F).op.HasPointwiseLeftKanExtension Q]
variable [∀ U : D, ∀ Q : (Over U)ᵒᵖ ⥤ A, (Over.forget U).op.HasPointwiseRightKanExtension Q]
variable [∀ U V : D, ∀ g : U ⟶ V, ∀ Q : (Over U)ᵒᵖ ⥤ A,
    (Over.map g).op.HasPointwiseRightKanExtension Q]
variable (hcover : CoverPreserving J K F)
variable {t : C} (ht : IsTerminal t) (ht' : IsTerminal (F.obj t))

end CategoryTheory.Functor
