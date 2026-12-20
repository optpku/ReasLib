/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Grothendieck.LowerShriek
public import ReasLib.CategoryTheory.Sites.Grothendieck.AugmentationTopos

/-!
# Inverse image of abelian sheaves along a fiberwise augmentation

The stage inverse images `a_n⁻¹` of an augmentation towards a site `D` on sheaves
of abelian groups, the identifications `f_φ⁻¹ a_m⁻¹ ≅ a_n⁻¹`, and the assembled
total inverse image `a⁻¹` on the Grothendieck construction.
-/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor
open scoped Simplicial

noncomputable section

universe u v w

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable {D : Type u} [Category.{v} D] (K : Precoverage D)
variable (u0 : F.obj (op ⦋0⦌) ⥤ D)
variable [h_fiberwise : IsFiberwiseSite F J]
variable [h_aug : IsAugmentation F J K u0]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
include h_fiberwise
include h_aug

/-- Stage inverse image `a_n⁻¹` of abelian sheaves, i.e. cocontinuous sheaf pullback along the
common composite `u_n`. -/
def IsAugmentation.abelianStageInverseImage (n : SimplexCategory) :
    Sheaf K.toGrothendieck AddCommGrpCat.{w} ⥤
      Sheaf (J (op n)).toGrothendieck AddCommGrpCat.{w} :=
  (IsAugmentation.stageFunctor F u0 n).sheafPullbackCocontinuous AddCommGrpCat.{w}
    (J (op n)).toGrothendieck K.toGrothendieck

/-- Unsheafified comparison of `a_n⁻¹ G` with the precomposition of `a_m⁻¹ G` along `u_φ`, using
the existing identification `u_φ ⋙ u_m ≅ u_n`. -/
private def IsAugmentation.abelianStageInverseImage_comp_whisker {m n : SimplexCategory}
    (φ : m ⟶ n) (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) :
    (presheafToSheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).obj
      ((IsAugmentation.stageFunctor F u0 n).op ⋙ G.obj) ≅
    (presheafToSheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).obj
      ((F.map φ.op).toFunctor.op ⋙
        (IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj) :=
  (presheafToSheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).mapIso
    (isoWhiskerRight (NatIso.op (IsAugmentation.stageFunctor_compIso F J K u0 φ)) G.obj)

/-- Sheafification of the unit identifying precomposition of `a_m⁻¹ G` with `f_φ⁻¹ a_m⁻¹ G`. -/
private def IsAugmentation.abelianStageInverseImage_comp_unit {m n : SimplexCategory}
    (φ : m ⟶ n) (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) :
    (presheafToSheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).obj
      ((F.map φ.op).toFunctor.op ⋙
        (IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj) ⟶
    ((F.map φ.op).toFunctor.sheafPullbackCocontinuous AddCommGrpCat.{w}
        (J (op n)).toGrothendieck (J (op m)).toGrothendieck).obj
      ((IsAugmentation.abelianStageInverseImage F J K u0 m).obj G) :=
  (presheafToSheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).map
    (whiskerLeft (F.map φ.op).toFunctor.op
      ((sheafificationAdjunction ((J (op m)).toGrothendieck) AddCommGrpCat.{w}).unit.app
        ((IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj)))

variable [∀ (m n : SimplexCategory) (φ : m ⟶ n)
    (P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

end CategoryTheory.Grothendieck

