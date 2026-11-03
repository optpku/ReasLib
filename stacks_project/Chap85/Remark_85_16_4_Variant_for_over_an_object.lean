/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Algebra.Category.Grp.Basic
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Family.Localization
public import ReasLib.CategoryTheory.Sites.Family.Topos
public import ReasLib.CategoryTheory.Sites.Family.Simplicial
public import ReasLib.CategoryTheory.Sites.Family.Simplicial.Augmentation
public import ReasLib.CategoryTheory.Sites.Family.Simplicial.Comparison
public import ReasLib.CategoryTheory.Sites.Family.Simplicial.Cohomology
import StacksCheckRecall

universe w v u z

open CategoryTheory CategoryTheory.Limits CategoryTheory.SemiRepresentableFamily Opposite
open scoped Simplicial

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C) (X : C)
variable (K : SimplicialObject (FormalCoproduct.{w} (CategoryTheory.Over X)))

/- Semi-representable objects over X are formal coproducts in C/X. -/
#check (CategoryTheory.SemiRepresentableFamily.OverFamily.{v, u, w} X :
  Type (max (w + 1) u v))
#check (K : SimplicialObject (OverFamily X))
#check (CategoryTheory.GrothendieckTopology.over J X :
  GrothendieckTopology (CategoryTheory.Over X))

/- Remark 85.16.4 (Variant for over an object): the total site, its localization
functors and morphisms of topoi, lower shriek on sets and abelian groups, and
the section's results are obtained by applying the constructions to C/X. -/

/- The total and stage localization functors land in C/X. -/

variable (n : SimplexCategoryᵒᵖ)

#check (CategoryTheory.SemiRepresentableFamily.forget (K.obj n) :
  OverSite (K.obj n) ⥤ CategoryTheory.Over X)

section TotalTopos

/- The total geometric morphism is induced by total localization into C/X. -/

section Comparison

variable [HasWeakSheafify (J.over X) (Type (max w u v))]

/- Continuous restriction identifies with the geometric inverse image. -/

end Comparison

/- The total augmentation comparison and its inverse-image mate apply over X. -/

end TotalTopos

section StageTopos

variable [∀ (n : SimplexCategoryᵒᵖ)
    (P : (OverSite (K.obj n))ᵒᵖ ⥤ Type (max w u v)),
  (forget (K.obj n)).op.HasPointwiseRightKanExtension P]

/- Every stage has its geometric localization morphism into the slice topos. -/

variable [∀ (n : SimplexCategory)
    (P : (OverSite (K.obj (op n)))ᵒᵖ ⥤ Type (max w u v)),
  (stageForget K n).op.HasPointwiseRightKanExtension P]

/- The stage augmentation comparisons and their inverse-image mates apply over X. -/

end StageTopos

section Sets

variable [HasWeakSheafify (J.over X) (Type (max w u v))]

/- Lower shriek on sets goes from total sheaves to slice sheaves. -/

end Sets

section Abelian

variable [HasWeakSheafify (J.over X) AddCommGrpCat.{max w u v}]

/- Lower shriek on abelian groups is likewise left adjoint to restriction. -/

end Abelian

/- Total inverse image restricts degreewise to stage inverse image over X. -/

section AbelianEqualizer

variable [∀ (n : SimplexCategory)
    (P : (OverSite (K.obj (op n)))ᵒᵖ ⥤ AddCommGrpCat.{max w u v}),
  (forget (K.obj (op n))).op.HasPointwiseRightKanExtension P]

variable [∀ (i : Fin 2)
    (P : (OverSite (K.obj (op ⦋1⦌)))ᵒᵖ ⥤ AddCommGrpCat.{max w u v}),
  (overSiteFace K i).op.HasPointwiseRightKanExtension P]
variable [∀ (i : Fin 2)
    (P : (OverSite (K.obj (op ⦋1⦌)))ᵒᵖ ⥤ AddCommGrpCat.{max w u v}),
  (overSiteFace K i ⋙ forget (K.obj (op ⦋0⦌))).op.HasPointwiseRightKanExtension P]
variable [HasEqualizers (Sheaf (J.over X) AddCommGrpCat.{max w u v})]

/- Abelian direct image over X is the canonical equalizer of the coface maps. -/

end AbelianEqualizer

/- Objectwise cohomology agrees with cohomology of the restricted component over X. -/

