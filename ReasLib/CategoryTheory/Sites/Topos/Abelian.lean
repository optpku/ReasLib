/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Topos.Morphism
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Grp.Limits

/-! # Abelian sheaves under geometric morphisms -/

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2000

@[expose] public section

noncomputable section

universe u v u' v' w

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

namespace CategoryTheory.MorphismOfTopoiIn

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget AddCommGrpCat.{w})]

private abbrev braiding (J : GrothendieckTopology C) : BraidedCategory (Sheaf J (Type w)) :=
  BraidedCategory.ofCartesianMonoidalCategory

section Comparison

variable [bJ : BraidedCategory (Sheaf J (Type w))]

private abbrev Internal (J : GrothendieckTopology C)
    [bJ : BraidedCategory (Sheaf J (Type w))] :=
  @CommGrp (Sheaf J (Type w)) _ _ bJ

private abbrev underlying (A : Sheaf J AddCommGrpCat.{w}) : Sheaf J (Type w) :=
  (sheafCompose J (forget AddCommGrpCat.{w})).obj A

private def internalOne (A : Sheaf J AddCommGrpCat.{w}) :
    𝟙_ (Sheaf J (Type w)) ⟶ underlying A :=
  ObjectProperty.homMk
    { app := fun V ↦ ↾fun _ ↦ (0 : A.obj.obj V)
      naturality := by intro V W f; ext x; exact ((A.obj.map f).hom.map_zero).symm }

private def internalMul (A : Sheaf J AddCommGrpCat.{w}) :
    underlying A ⊗ underlying A ⟶ underlying A :=
  ObjectProperty.homMk
    { app := fun V ↦ ↾(fun x : A.obj.obj V × A.obj.obj V ↦ x.1 + x.2)
      naturality := by intro V W f; ext x; exact ((A.obj.map f).hom.map_add x.1 x.2).symm }

private def internalInv (A : Sheaf J AddCommGrpCat.{w}) : underlying A ⟶ underlying A :=
  ObjectProperty.homMk
    { app := fun V ↦ ↾(fun x : A.obj.obj V ↦ -x)
      naturality := by intro V W f; ext x; exact ((A.obj.map f).hom.map_neg x).symm }

private def evaluationAt (J : GrothendieckTopology C) (V : Cᵒᵖ) :
    Sheaf J (Type w) ⥤ Type w :=
  sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj V

private def sectionFunctor (J : GrothendieckTopology C)
    [bJ : BraidedCategory (Sheaf J (Type w))] (V : Cᵒᵖ) :
    (Internal J (bJ := bJ)) ⥤ AddCommGrpCat.{w} :=
  (@Functor.mapCommGrp (Sheaf J (Type w)) _ _ bJ
    (Type w) _ _ inferInstance (evaluationAt J V)
    (@Functor.Braided.ofChosenFiniteProducts _ _ _ _ _ _ bJ inferInstance
      (evaluationAt J V) (by dsimp [evaluationAt]; infer_instance))) ⋙
    commGrpTypeEquivalenceCommGrp.functor ⋙ commGroupAddCommGroupEquivalence.functor

private def sectionZero (F : Internal J (bJ := bJ)) (V : Cᵒᵖ) : F.X.obj.obj V :=
  @Zero.zero ((sectionFunctor J (bJ := bJ) V).obj F) inferInstance

private def sectionAdd (F : Internal J (bJ := bJ)) (V : Cᵒᵖ)
    (x y : F.X.obj.obj V) : F.X.obj.obj V :=
  @HAdd.hAdd ((sectionFunctor J (bJ := bJ) V).obj F)
    ((sectionFunctor J (bJ := bJ) V).obj F) ((sectionFunctor J (bJ := bJ) V).obj F)
    inferInstance x y

private abbrev reconstructionLaws (J : GrothendieckTopology C)
    [bJ : BraidedCategory (Sheaf J (Type w))] : Prop :=
  (∀ (F : Internal J (bJ := bJ)) {V W : Cᵒᵖ} (g : V ⟶ W),
    (F.X.obj.map g (sectionZero F V) = sectionZero F W) ∧
    ∀ x y : F.X.obj.obj V,
      F.X.obj.map g (sectionAdd F V x y) =
        sectionAdd F W (F.X.obj.map g x) (F.X.obj.map g y)) ∧
  (∀ {F G : Internal J (bJ := bJ)} (α : F ⟶ G) (V : Cᵒᵖ),
    ((CommGrp.forget _).map α).hom.app V (sectionZero F V) = sectionZero G V) ∧
  (∀ {F G : Internal J (bJ := bJ)} (α : F ⟶ G) (V : Cᵒᵖ) (x y : F.X.obj.obj V),
    ((CommGrp.forget _).map α).hom.app V (sectionAdd F V x y) =
      sectionAdd G V (((CommGrp.forget _).map α).hom.app V x)
        (((CommGrp.forget _).map α).hom.app V y))

private def fromPresheaf (h : reconstructionLaws J (bJ := bJ)) (F : Internal J (bJ := bJ)) :
    Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj V := (sectionFunctor J (bJ := bJ) V).obj F
  map g := AddCommGrpCat.ofHom
    { toFun := F.X.obj.map g
      map_zero' := (h.1 F g).1
      map_add' := (h.1 F g).2 }
  map_id V := by ext x; exact ConcreteCategory.congr_hom (F.X.obj.map_id V) x
  map_comp g h := by ext x; exact ConcreteCategory.congr_hom (F.X.obj.map_comp g h) x

end Comparison

variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
variable [K.HasSheafCompose (forget AddCommGrpCat.{w})]

private def mapInternal (F : Sheaf J (Type w) ⥤ Sheaf K (Type w))
    (h : PreservesFiniteProducts F) :
    @CommGrp (Sheaf J (Type w)) _ _ (braiding J) ⥤
      @CommGrp (Sheaf K (Type w)) _ _ (braiding K) :=
  @Functor.mapCommGrp (Sheaf J (Type w)) _ _ (braiding J)
    (Sheaf K (Type w)) _ _ (braiding K) F
    (@Functor.Braided.ofChosenFiniteProducts
      (Sheaf J (Type w)) _ _ (Sheaf K (Type w)) _ _ (braiding J) (braiding K) F h)

omit [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w})] in
private theorem inverseProducts (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    PreservesFiniteProducts f.inverseImage :=
  ⟨fun n ↦ (LeftExactAdjunction.inverseImagePreservesFiniteLimits f).preservesFiniteLimits
    (Discrete (Fin n))⟩

end CategoryTheory.MorphismOfTopoiIn
