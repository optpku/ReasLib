/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.IndexedProduct.Op
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Compatible families for opposite-oriented indexed products

For an indexing presheaf `U : Dᵒᵖ ⥤ Type w` and `C`-valued functors `V` and `W`, this
module packages compatible degreewise families of maps from `V` to `W` indexed by `U`.
When `indexedProd.op U W` exists, such families are represented by the opposite-oriented
indexed product.

This is the covariant-valued counterpart of `Functor.indexedProd.HomFamily`. It is the
category-generic universal-property owner used by cosimplicial cotensors.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

noncomputable section

universe w i d v u

namespace CategoryTheory.Functor

variable {D : Type i} [Category.{d} D] {C : Type u} [Category.{v} C]

namespace indexedProd.op

section Families

variable (U : Dᵒᵖ ⥤ Type w) (V W : D ⥤ C)

/-- A degreewise family of morphisms from `V` to `W`, indexed by the elements of the
presheaf `U`. -/
@[stacks 0B15 "opposite indexed-product Hom families"]
abbrev HomFamily :=
  ∀ Delta : D, U.obj (Opposite.op Delta) → (V.obj Delta ⟶ W.obj Delta)

namespace HomFamily

/-- Compatibility of an opposite indexed-product Hom family with the covariant structure
maps of `V` and `W`. -/
@[stacks 0B15 "compatibility of opposite indexed-product morphism families"]
def IsCompatible {U : Dᵒᵖ ⥤ Type w} {V W : D ⥤ C}
    (F : HomFamily U V W) : Prop :=
  ∀ ⦃Delta Delta' : D⦄ (f : Delta ⟶ Delta') (u : U.obj (Opposite.op Delta')),
    V.map f ≫ F Delta' u = F Delta (U.map f.op u) ≫ W.map f

/-- A family is compatible precisely when it satisfies the displayed covariant naturality
equations. -/
@[stacks 0B15 "opposite indexed-product compatibility equations"]
theorem isCompatible_iff {U : Dᵒᵖ ⥤ Type w} {V W : D ⥤ C}
    (F : HomFamily U V W) :
    F.IsCompatible ↔
      ∀ ⦃Delta Delta' : D⦄ (f : Delta ⟶ Delta')
          (u : U.obj (Opposite.op Delta')),
        V.map f ≫ F Delta' u = F Delta (U.map f.op u) ≫ W.map f := Iff.rfl

/-- Compatible degreewise morphism families for an opposite-oriented indexed product. -/
@[stacks 0B15 "compatible opposite indexed-product morphism families"]
abbrev Compatible :=
  { F : HomFamily U V W // F.IsCompatible }

end HomFamily

end Families

section TargetVariable

/-- Postcompose every component of a compatible opposite indexed-product family. -/
@[stacks 0B15 "postcomposition of compatible opposite indexed-product families"]
def HomFamily.postcompose {U : Dᵒᵖ ⥤ Type w} {V W W' : D ⥤ C}
    (g : W ⟶ W') (F : HomFamily.Compatible U V W) :
    HomFamily U V W' :=
  fun Delta u ↦ F.1 Delta u ≫ g.app Delta

/-- Evaluate target postcomposition at one degree and one index. -/
@[simp, stacks 0B15 "opposite indexed-product target postcomposition component"]
theorem HomFamily.postcompose.apply {U : Dᵒᵖ ⥤ Type w}
    {V W W' : D ⥤ C} (g : W ⟶ W')
    (F : HomFamily.Compatible U V W) (Delta : D) (u : U.obj (Opposite.op Delta)) :
    HomFamily.postcompose g F Delta u = F.1 Delta u ≫ g.app Delta := rfl

/-- Postcomposition preserves compatibility of opposite indexed-product families. -/
@[stacks 0B15 "postcomposition preserves opposite indexed-product compatibility"]
theorem HomFamily.postcompose.isCompatible {U : Dᵒᵖ ⥤ Type w}
    {V W W' : D ⥤ C} (g : W ⟶ W')
    (F : HomFamily.Compatible U V W) :
    (HomFamily.postcompose g F).IsCompatible := by
  intro Delta Delta' f u
  change V.map f ≫ (F.1 Delta' u ≫ g.app Delta') =
    (F.1 Delta (U.map f.op u) ≫ g.app Delta) ≫ W'.map f
  rw [← Category.assoc, F.property f u, Category.assoc, g.naturality,
    ← Category.assoc]

/-- Postcomposition as a morphism between compatible-family types. -/
@[stacks 0B15 "postcomposition map on compatible opposite indexed-product families"]
def HomFamily.postcompose.map {U : Dᵒᵖ ⥤ Type w} {V W W' : D ⥤ C}
    (g : W ⟶ W') :
    HomFamily.Compatible U V W ⟶ HomFamily.Compatible U V W' :=
  TypeCat.ofHom fun F ↦
    ⟨HomFamily.postcompose g F, HomFamily.postcompose.isCompatible g F⟩

/-- Evaluate bundled target postcomposition at one degree and one index. -/
@[simp, stacks 0B15 "bundled opposite indexed-product target postcomposition component"]
theorem HomFamily.postcompose.map.apply {U : Dᵒᵖ ⥤ Type w}
    {V W W' : D ⥤ C} (g : W ⟶ W')
    (F : HomFamily.Compatible U V W) (Delta : D) (u : U.obj (Opposite.op Delta)) :
    (HomFamily.postcompose.map g F).1 Delta u =
      F.1 Delta u ≫ g.app Delta := rfl

/-- Postcomposition by an identity induces the identity on compatible families. -/
@[simp, stacks 0B15 "identity postcomposition on opposite indexed-product families"]
theorem HomFamily.postcompose.map_id (U : Dᵒᵖ ⥤ Type w)
    (V W : D ⥤ C) :
    HomFamily.postcompose.map (U := U) (V := V) (𝟙 W) =
      𝟙 (HomFamily.Compatible U V W) := by
  apply ConcreteCategory.hom_ext
  intro F
  apply Subtype.ext
  funext Delta u
  change F.1 Delta u ≫ 𝟙 (W.obj Delta) = F.1 Delta u
  exact Category.comp_id _

/-- Postcomposition of compatible families respects composition. -/
@[simp, stacks 0B15 "composition of postcomposition maps on opposite indexed-product families"]
theorem HomFamily.postcompose.map_comp (U : Dᵒᵖ ⥤ Type w) (V : D ⥤ C)
    {W₁ W₂ W₃ : D ⥤ C} (g : W₁ ⟶ W₂) (h : W₂ ⟶ W₃) :
    HomFamily.postcompose.map (U := U) (V := V) (g ≫ h) =
      HomFamily.postcompose.map (U := U) (V := V) g ≫
        HomFamily.postcompose.map (U := U) (V := V) h := by
  apply ConcreteCategory.hom_ext
  intro F
  apply Subtype.ext
  funext Delta u
  change F.1 Delta u ≫ (g.app Delta ≫ h.app Delta) =
    (F.1 Delta u ≫ g.app Delta) ≫ h.app Delta
  exact (Category.assoc _ _ _).symm

end TargetVariable

section SourceVariable

/-- Precompose every component of a compatible opposite indexed-product family. -/
@[stacks 0B15 "precomposition of compatible opposite indexed-product families"]
def HomFamily.precompose {U : Dᵒᵖ ⥤ Type w} {V₁ V₂ W : D ⥤ C}
    (f : V₁ ⟶ V₂) (F : HomFamily.Compatible U V₂ W) :
    HomFamily U V₁ W :=
  fun Delta u ↦ f.app Delta ≫ F.1 Delta u

/-- Evaluate source precomposition at one degree and one index. -/
@[simp, stacks 0B15 "opposite indexed-product source precomposition component"]
theorem HomFamily.precompose.apply {U : Dᵒᵖ ⥤ Type w}
    {V₁ V₂ W : D ⥤ C} (f : V₁ ⟶ V₂)
    (F : HomFamily.Compatible U V₂ W) (Delta : D) (u : U.obj (Opposite.op Delta)) :
    HomFamily.precompose f F Delta u = f.app Delta ≫ F.1 Delta u := rfl

/-- Precomposition preserves compatibility of opposite indexed-product families. -/
@[stacks 0B15 "precomposition preserves opposite indexed-product compatibility"]
theorem HomFamily.precompose.isCompatible {U : Dᵒᵖ ⥤ Type w}
    {V₁ V₂ W : D ⥤ C} (f : V₁ ⟶ V₂)
    (F : HomFamily.Compatible U V₂ W) :
    (HomFamily.precompose f F).IsCompatible := by
  intro Delta Delta' g u
  change V₁.map g ≫ (f.app Delta' ≫ F.1 Delta' u) =
    (f.app Delta ≫ F.1 Delta (U.map g.op u)) ≫ W.map g
  rw [← Category.assoc, f.naturality, Category.assoc, F.property g u,
    ← Category.assoc]

/-- Precomposition as a morphism between compatible-family types. -/
@[stacks 0B15 "precomposition map on compatible opposite indexed-product families"]
def HomFamily.precompose.map {U : Dᵒᵖ ⥤ Type w} {V₁ V₂ W : D ⥤ C}
    (f : V₁ ⟶ V₂) :
    HomFamily.Compatible U V₂ W ⟶ HomFamily.Compatible U V₁ W :=
  TypeCat.ofHom fun F ↦
    ⟨HomFamily.precompose f F, HomFamily.precompose.isCompatible f F⟩

/-- Evaluate bundled source precomposition at one degree and one index. -/
@[simp, stacks 0B15 "bundled opposite indexed-product source precomposition component"]
theorem HomFamily.precompose.map.apply {U : Dᵒᵖ ⥤ Type w}
    {V₁ V₂ W : D ⥤ C} (f : V₁ ⟶ V₂)
    (F : HomFamily.Compatible U V₂ W) (Delta : D) (u : U.obj (Opposite.op Delta)) :
    (HomFamily.precompose.map f F).1 Delta u =
      f.app Delta ≫ F.1 Delta u := rfl

/-- Precomposition by an identity induces the identity on compatible families. -/
@[simp, stacks 0B15 "identity precomposition on opposite indexed-product families"]
theorem HomFamily.precompose.map_id (U : Dᵒᵖ ⥤ Type w)
    (V W : D ⥤ C) :
    HomFamily.precompose.map (U := U) (W := W) (𝟙 V) =
      𝟙 (HomFamily.Compatible U V W) := by
  apply ConcreteCategory.hom_ext
  intro F
  apply Subtype.ext
  funext Delta u
  change 𝟙 (V.obj Delta) ≫ F.1 Delta u = F.1 Delta u
  exact Category.id_comp _

/-- Precomposition reverses composition of source morphisms. -/
@[simp, stacks 0B15 "composition of precomposition maps on opposite indexed-product families"]
theorem HomFamily.precompose.map_comp (U : Dᵒᵖ ⥤ Type w) (W : D ⥤ C)
    {V₁ V₂ V₃ : D ⥤ C} (f : V₁ ⟶ V₂) (g : V₂ ⟶ V₃) :
    HomFamily.precompose.map (U := U) (W := W) (f ≫ g) =
      HomFamily.precompose.map (U := U) (W := W) g ≫
        HomFamily.precompose.map (U := U) (W := W) f := by
  apply ConcreteCategory.hom_ext
  intro F
  apply Subtype.ext
  funext Delta u
  change (f.app Delta ≫ g.app Delta) ≫ F.1 Delta u =
    f.app Delta ≫ (g.app Delta ≫ F.1 Delta u)
  exact Category.assoc _ _ _

/-- Compatible opposite indexed-product families as a contravariant functor of their source. -/
@[stacks 0B15 "compatible opposite indexed-product Hom-family functor"]
def HomFamily.functor (U : Dᵒᵖ ⥤ Type w) (W : D ⥤ C) :
    (D ⥤ C)ᵒᵖ ⥤ Type (max i w v) where
  obj V := HomFamily.Compatible U V.unop W
  map f := HomFamily.precompose.map (U := U) (W := W) f.unop
  map_id V := HomFamily.precompose.map_id U V.unop W
  map_comp f g := HomFamily.precompose.map_comp U W g.unop f.unop

end SourceVariable

section IndexVariable

/-- Restrict a compatible family along a morphism of indexing presheaves. -/
@[stacks 0B15 "restriction of compatible opposite indexed-product families"]
def HomFamily.restrict {U₁ U₂ : Dᵒᵖ ⥤ Type w} {V W : D ⥤ C}
    (a : U₁ ⟶ U₂) (F : HomFamily.Compatible U₂ V W) :
    HomFamily U₁ V W :=
  fun Delta u ↦ F.1 Delta (a.app (Opposite.op Delta) u)

/-- Evaluate index restriction at one degree and one index. -/
@[simp, stacks 0B15 "opposite indexed-product index restriction component"]
theorem HomFamily.restrict.apply {U₁ U₂ : Dᵒᵖ ⥤ Type w}
    {V W : D ⥤ C} (a : U₁ ⟶ U₂)
    (F : HomFamily.Compatible U₂ V W) (Delta : D)
    (u : U₁.obj (Opposite.op Delta)) :
    HomFamily.restrict a F Delta u = F.1 Delta (a.app (Opposite.op Delta) u) := rfl

/-- Restriction preserves compatibility of opposite indexed-product families. -/
@[stacks 0B15 "restriction preserves opposite indexed-product compatibility"]
theorem HomFamily.restrict.isCompatible {U₁ U₂ : Dᵒᵖ ⥤ Type w}
    {V W : D ⥤ C} (a : U₁ ⟶ U₂)
    (F : HomFamily.Compatible U₂ V W) :
    (HomFamily.restrict a F).IsCompatible := by
  intro Delta Delta' f u
  change V.map f ≫ F.1 Delta' (a.app (Opposite.op Delta') u) =
    F.1 Delta (a.app (Opposite.op Delta) (U₁.map f.op u)) ≫ W.map f
  rw [a.naturality_apply]
  exact F.property f (a.app (Opposite.op Delta') u)

/-- Restriction as a morphism between compatible-family types. -/
@[stacks 0B15 "restriction map on compatible opposite indexed-product families"]
def HomFamily.restrict.map {U₁ U₂ : Dᵒᵖ ⥤ Type w} {V W : D ⥤ C}
    (a : U₁ ⟶ U₂) :
    HomFamily.Compatible U₂ V W ⟶ HomFamily.Compatible U₁ V W :=
  TypeCat.ofHom fun F ↦
    ⟨HomFamily.restrict a F, HomFamily.restrict.isCompatible a F⟩

/-- Evaluate bundled index restriction at one degree and one index. -/
@[simp, stacks 0B15 "bundled opposite indexed-product index restriction component"]
theorem HomFamily.restrict.map.apply {U₁ U₂ : Dᵒᵖ ⥤ Type w}
    {V W : D ⥤ C} (a : U₁ ⟶ U₂)
    (F : HomFamily.Compatible U₂ V W) (Delta : D)
    (u : U₁.obj (Opposite.op Delta)) :
    (HomFamily.restrict.map a F).1 Delta u =
      F.1 Delta (a.app (Opposite.op Delta) u) := rfl

/-- Restriction along an identity induces the identity on compatible families. -/
@[simp, stacks 0B15 "identity restriction on opposite indexed-product families"]
theorem HomFamily.restrict.map_id (U : Dᵒᵖ ⥤ Type w)
    (V W : D ⥤ C) :
    HomFamily.restrict.map (V := V) (W := W) (𝟙 U) =
      𝟙 (HomFamily.Compatible U V W) := by
  apply ConcreteCategory.hom_ext
  intro F
  apply Subtype.ext
  rfl

/-- Restriction reverses composition of indexing-presheaf morphisms. -/
@[simp, stacks 0B15 "composition of restriction maps on opposite indexed-product families"]
theorem HomFamily.restrict.map_comp (V W : D ⥤ C)
    {U₁ U₂ U₃ : Dᵒᵖ ⥤ Type w} (a : U₁ ⟶ U₂) (b : U₂ ⟶ U₃) :
    HomFamily.restrict.map (V := V) (W := W) (a ≫ b) =
      HomFamily.restrict.map (V := V) (W := W) b ≫
        HomFamily.restrict.map (V := V) (W := W) a := by
  apply ConcreteCategory.hom_ext
  intro F
  apply Subtype.ext
  rfl

/-- Restriction along the inverse of an index isomorphism undoes restriction along its
forward map. -/
@[stacks 0B15 "opposite index-isomorphism restriction left inverse"]
theorem HomFamily.restrict.left_inv {U₁ U₂ : Dᵒᵖ ⥤ Type w} {V W : D ⥤ C}
    (e : U₁ ≅ U₂) (F : HomFamily.Compatible U₂ V W) :
    HomFamily.restrict.map (V := V) (W := W) e.inv
        (HomFamily.restrict.map (V := V) (W := W) e.hom F) =
      F := by
  apply Subtype.ext
  funext Delta u
  change F.1 Delta (e.hom.app (Opposite.op Delta) (e.inv.app (Opposite.op Delta) u)) = F.1 Delta u
  exact congrArg (F.1 Delta)
    (ConcreteCategory.congr_hom (e.inv_hom_id_app (Opposite.op Delta)) u)

/-- Restriction along an index isomorphism undoes restriction along its inverse. -/
@[stacks 0B15 "opposite index-isomorphism restriction right inverse"]
theorem HomFamily.restrict.right_inv {U₁ U₂ : Dᵒᵖ ⥤ Type w} {V W : D ⥤ C}
    (e : U₁ ≅ U₂) (F : HomFamily.Compatible U₁ V W) :
    HomFamily.restrict.map (V := V) (W := W) e.hom
        (HomFamily.restrict.map (V := V) (W := W) e.inv F) =
      F := by
  apply Subtype.ext
  funext Delta u
  change F.1 Delta (e.inv.app (Opposite.op Delta) (e.hom.app (Opposite.op Delta) u)) = F.1 Delta u
  exact congrArg (F.1 Delta)
    (ConcreteCategory.congr_hom (e.hom_inv_id_app (Opposite.op Delta)) u)

/-- An isomorphism of indexing presheaves induces an equivalence of compatible families, in
the contravariant direction of index restriction. -/
@[stacks 0B15 "opposite compatible-family equivalence under index isomorphism"]
def HomFamily.restrictEquiv {U₁ U₂ : Dᵒᵖ ⥤ Type w}
    (e : U₁ ≅ U₂) (V W : D ⥤ C) :
    HomFamily.Compatible U₂ V W ≃ HomFamily.Compatible U₁ V W where
  toFun := HomFamily.restrict.map (V := V) (W := W) e.hom
  invFun := HomFamily.restrict.map (V := V) (W := W) e.inv
  left_inv := HomFamily.restrict.left_inv e
  right_inv := HomFamily.restrict.right_inv e

/-- The forward map of `restrictEquiv` is restriction along the forward index map. -/
@[simp, stacks 0B15 "opposite index-isomorphism family equivalence forward map"]
theorem HomFamily.restrictEquiv.apply {U₁ U₂ : Dᵒᵖ ⥤ Type w}
    (e : U₁ ≅ U₂) (V W : D ⥤ C) (F : HomFamily.Compatible U₂ V W) :
    HomFamily.restrictEquiv e V W F =
      HomFamily.restrict.map (V := V) (W := W) e.hom F := rfl

/-- The inverse map of `restrictEquiv` is restriction along the inverse index map. -/
@[simp, stacks 0B15 "opposite index-isomorphism family equivalence inverse map"]
theorem HomFamily.restrictEquiv.symm_apply {U₁ U₂ : Dᵒᵖ ⥤ Type w}
    (e : U₁ ≅ U₂) (V W : D ⥤ C) (F : HomFamily.Compatible U₁ V W) :
    (HomFamily.restrictEquiv e V W).symm F =
      HomFamily.restrict.map (V := V) (W := W) e.inv F := rfl

/-- Evaluate index-isomorphism restriction at one degree and one index. -/
@[simp, stacks 0B15 "opposite index-isomorphism family equivalence component"]
theorem HomFamily.restrictEquiv.apply_apply {U₁ U₂ : Dᵒᵖ ⥤ Type w}
    (e : U₁ ≅ U₂) (V W : D ⥤ C) (F : HomFamily.Compatible U₂ V W)
    (Delta : D) (u : U₁.obj (Opposite.op Delta)) :
    (HomFamily.restrictEquiv e V W F).1 Delta u =
      F.1 Delta (e.hom.app (Opposite.op Delta) u) := rfl

/-- Evaluate inverse index-isomorphism restriction at one degree and one index. -/
@[simp, stacks 0B15 "opposite inverse index-isomorphism family equivalence component"]
theorem HomFamily.restrictEquiv.symm_apply_apply {U₁ U₂ : Dᵒᵖ ⥤ Type w}
    (e : U₁ ≅ U₂) (V W : D ⥤ C) (F : HomFamily.Compatible U₁ V W)
    (Delta : D) (u : U₂.obj (Opposite.op Delta)) :
    ((HomFamily.restrictEquiv e V W).symm F).1 Delta u =
      F.1 Delta (e.inv.app (Opposite.op Delta) u) := rfl

end IndexVariable

section Variance

/-- Source precomposition commutes with target postcomposition. -/
@[simp, stacks 0B15 "source-target interchange for opposite indexed-product families"]
theorem HomFamily.precompose.postcompose
    {U : Dᵒᵖ ⥤ Type w} {V₁ V₂ W₁ W₂ : D ⥤ C}
    (f : V₁ ⟶ V₂) (g : W₁ ⟶ W₂) :
    HomFamily.precompose.map (U := U) (W := W₁) f ≫
        HomFamily.postcompose.map (U := U) (V := V₁) g =
      HomFamily.postcompose.map (U := U) (V := V₂) g ≫
        HomFamily.precompose.map (U := U) (W := W₂) f := by
  apply ConcreteCategory.hom_ext
  intro F
  apply Subtype.ext
  funext Delta u
  change (f.app Delta ≫ F.1 Delta u) ≫ g.app Delta =
    f.app Delta ≫ (F.1 Delta u ≫ g.app Delta)
  exact Category.assoc _ _ _

/-- Index restriction commutes with target postcomposition. -/
@[simp, stacks 0B15 "index-target interchange for opposite indexed-product families"]
theorem HomFamily.restrict.postcompose
    {U₁ U₂ : Dᵒᵖ ⥤ Type w} {V W₁ W₂ : D ⥤ C}
    (a : U₁ ⟶ U₂) (g : W₁ ⟶ W₂) :
    HomFamily.restrict.map (V := V) (W := W₁) a ≫
        HomFamily.postcompose.map (U := U₁) (V := V) g =
      HomFamily.postcompose.map (U := U₂) (V := V) g ≫
        HomFamily.restrict.map (V := V) (W := W₂) a := by
  apply ConcreteCategory.hom_ext
  intro F
  apply Subtype.ext
  rfl

/-- Index restriction commutes with source precomposition. -/
@[simp, stacks 0B15 "index-source interchange for opposite indexed-product families"]
theorem HomFamily.restrict.precompose
    {U₁ U₂ : Dᵒᵖ ⥤ Type w} {V₁ V₂ W : D ⥤ C}
    (a : U₁ ⟶ U₂) (f : V₁ ⟶ V₂) :
    HomFamily.restrict.map (V := V₂) (W := W) a ≫
        HomFamily.precompose.map (U := U₁) (W := W) f =
      HomFamily.precompose.map (U := U₂) (W := W) f ≫
        HomFamily.restrict.map (V := V₁) (W := W) a := by
  apply ConcreteCategory.hom_ext
  intro F
  apply Subtype.ext
  rfl

end Variance

section UniversalProperty

end UniversalProperty

end indexedProd.op

end CategoryTheory.Functor
