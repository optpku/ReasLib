/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.GlobalSections.ToposMorphism
public import ReasLib.CategoryTheory.Sites.Topos.Abelian
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer

/-! # Abelian global sections under morphisms of topoi -/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v u' v' w

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify J (Type w)]
variable [J.HasSheafCompose (forget AddCommGrpCat.{w})]
variable [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]
variable [HasGlobalSectionsFunctor J (Type w)]

private def globalSectionsToUnderlying (F : Sheaf J AddCommGrpCat.{w})
    (x : (Γ J AddCommGrpCat.{w}).obj F) :
    (Γ J (Type w)).obj ((sheafCompose J (forget AddCommGrpCat.{w})).obj F) :=
  (ΓObjEquivSections J _).symm
    ⟨fun V ↦ ΓRes F V x, fun {_ _} g ↦
      ConcreteCategory.congr_hom (ΓRes_map F g) x⟩

private def globalSectionsFromUnderlying (F : Sheaf J AddCommGrpCat.{w})
    (x : (Γ J (Type w)).obj ((sheafCompose J (forget AddCommGrpCat.{w})).obj F)) :
    (Γ J AddCommGrpCat.{w}).obj F :=
  (globalSectionsEquivConstantIntegerSheafHomOnSite J F).symm
    (((sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv _ _).symm
      { app := fun V ↦ AddCommGrpCat.ofHom
          (uliftZMultiplesHom (F.obj.obj V) ((ΓObjEquivSections J _ x).val V))
        naturality := by
          intro V W g
          ext n
          change uliftZMultiplesHom (F.obj.obj W) ((ΓObjEquivSections J _ x).val W) n =
            (F.obj.map g)
              (uliftZMultiplesHom (F.obj.obj V) ((ΓObjEquivSections J _ x).val V) n)
          simp only [uliftZMultiplesHom_apply_apply, map_zsmul]
          exact congrArg (fun y : F.obj.obj W ↦ n.down • y)
            ((ΓObjEquivSections J _ x).property g).symm })

end CategoryTheory.Sheaf

namespace CategoryTheory.MorphismOfTopoiIn

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
variable [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
variable [J.HasSheafCompose (forget AddCommGrpCat.{w})]
variable [K.HasSheafCompose (forget AddCommGrpCat.{w})]
variable [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]
variable [HasGlobalSectionsFunctor K AddCommGrpCat.{w}]
variable [HasGlobalSectionsFunctor J (Type w)] [HasGlobalSectionsFunctor K (Type w)]
variable (f : MorphismOfTopoiIn.{u, u', v, v', w} J K)

end CategoryTheory.MorphismOfTopoiIn
