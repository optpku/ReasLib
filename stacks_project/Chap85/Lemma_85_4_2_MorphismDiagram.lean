/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import ReasLib.CategoryTheory.Sites.Topos.TwoMorphism
public import ReasLib.CategoryTheory.Sites.Simplicial.AugmentationTopos
import StacksCheckRecall
public import stacks_project.Chap07.Definition_7_14_1
public import stacks_project.Chap85.Lemma_85_3_4_Comparison
public import stacks_project.Chap85.Lemma_85_3_5_Stage
public import stacks_project.Chap85.Remark_85_4_1_MorphismDiagram

/-!
# Augmentation morphisms of topoi, covariant case

An exact-site augmentation `u0` of a morphism diagram induces stage morphisms of
topoi `a_n` and a total morphism `a : Sh(C_total) ⟶ Sh(D)` whose inverse image is
the sheaf system of the functors `a_n⁻¹` and whose direct image is the equalizer of
the two coface maps `a_{0,*} F_0 ⇉ a_{1,*} F_1`.
-/

@[expose] public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MorphismOfTopoiIn Simplicial

noncomputable section

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable {D : Type u} [Category.{v} D] (K : Precoverage D)
variable (u0 : D ⥤ C.obj ⦋0⦌)
variable [HasWeakSheafify K.toGrothendieck (Type w)]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]

variable [∀ P : Dᵒᵖ ⥤ Type w, u0.op.HasLeftKanExtension P]
variable [∀ (n : SimplexCategory) (P : Dᵒᵖ ⥤ Type w),
    (IsAugmentation.stageFunctor C u0 n).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [HasEqualizers (Sheaf K.toGrothendieck (Type w))]
variable [h_morphism : IsMorphismDiagram C J]
variable [h_aug : IsAugmentation C J K u0]
include h_morphism
include h_aug

/-- Structure-map morphism of topoi `f_φ` of the ambient morphism diagram. -/
abbrev IsAugmentation.faceTopos {m n : SimplexCategory} (φ : m ⟶ n) :
    MorphismOfTopoiIn (J m).toGrothendieck (J n).toGrothendieck :=
  SimplicialSites.toposMap.{u, v, w} C J φ

/- Lemma 85.4.2: case A, stageTopos. -/

/- Lemma 85.4.2: case A, totalTopos. -/

/- Lemma 85.4.2: case A, stageTopos_comp. -/

/- Lemma 85.4.2: case A, pushforwardFork_isLimit. -/

variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]

/- Lemma 85.4.2: case A, totalTopos_comp_ofStage. -/

end CategoryTheory.SimplicialSites
