/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Definition
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Construction
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Basic

/-!
# The bicategory of categories cofibered in groupoids

The full subbicategory of `BasedCategory C` on projections `p` with
`Functor.IsFibered.InGroupoids p.op`, together with object constructors, forgetful views, and
the identity/product API.
-/

@[expose] public section

universe u v w vS vB

namespace CategoryTheory

open Bicategory
open ObjectProperty
open BasedFunctor
open BasedCategory
open scoped Bicategory BasedFunctor

variable {C : Type u} [Category.{v} C]

/-- The object property on `BasedCategory C` selecting projections cofibered in groupoids. -/
abbrev BasedCategory.isCofiberedInGroupoids (C : Type u) [Category.{v} C] :
    ObjectProperty (BasedCategory.{vS, w} C) :=
  fun X ↦ Functor.IsFibered.InGroupoids X.p.op

namespace BasedCategory.isCofiberedInGroupoids

end BasedCategory.isCofiberedInGroupoids

set_option linter.checkUnivs false in
/-- Categories cofibered in groupoids over `C` form the full induced `2`-category of
`BasedCategory C` cut out by `BasedCategory.isCofiberedInGroupoids`. -/
abbrev CofiberedCategoryOver.Groupoids (C : Type u) [Category.{v} C] :=
  ((BasedCategory.isCofiberedInGroupoids C :
    ObjectProperty (BasedCategory.{vS, w} C))).FullSubbicategory

namespace CofiberedCategoryOver.Groupoids

/-- Build a bundled category cofibered in groupoids over `C` from a functor to `C`. -/
def ofFunctor {S : Type w} [Category.{vS} S] (p : S ⥤ C)
    [h : Functor.IsFibered.InGroupoids p.op] :
    CofiberedCategoryOver.Groupoids C :=
  ⟨BasedCategory.ofFunctor p, h⟩

/-- The underlying based category over `C`. -/
abbrev toBasedCategory (X : CofiberedCategoryOver.Groupoids C) : BasedCategory.{vS, w} C :=
  X.1

/-- The total category of a bundled category cofibered in groupoids over `C`. -/
abbrev total (X : CofiberedCategoryOver.Groupoids C) :=
  X.toBasedCategory.obj

/-- The projection functor of a bundled category cofibered in groupoids over `C`. -/
abbrev p (X : CofiberedCategoryOver.Groupoids C) :=
  X.toBasedCategory.p

/-- The canonical projection of `ofFunctor p` is the supplied functor `p`. -/
@[simp]
theorem ofFunctor_p {S : Type w} [Category.{vS} S] (p : S ⥤ C)
    [Functor.IsFibered.InGroupoids p.op] : (ofFunctor p).p = p := rfl

/-- A based category lies in `CofiberedCategoryOver.Groupoids C` precisely when its
opposite projection is fibred in groupoids. -/
theorem spec {X : BasedCategory.{vS, w} C} :
    isCofiberedInGroupoids C X ↔ Functor.IsFibered.InGroupoids X.p.op := Iff.rfl

/-- The projection of a bundled category cofibered in groupoids is cofibered in groupoids. -/
instance projectionInGroupoids (X : CofiberedCategoryOver.Groupoids C) :
    Functor.IsFibered.InGroupoids X.p.op := X.property

/-- Canonical coercion to the ambient based-category API. -/
instance coeBasedCategory : CoeOut (CofiberedCategoryOver.Groupoids C) (BasedCategory.{vS, w} C) where
  coe X := X.toBasedCategory

variable (C) in
/-- The canonical strict inclusion into the ambient `2`-category of based categories. -/
abbrev toBased : StrictPseudofunctor
    (CofiberedCategoryOver.Groupoids C) (BasedCategory.{vS, w} C) :=
  ObjectProperty.FullSubbicategory.ι _

variable {X Y : CofiberedCategoryOver.Groupoids C}

/-- The underlying based functor of a morphism of categories cofibered in groupoids over `C`. -/
abbrev toBasedFunctor (F : X ⟶ Y) : X.toBasedCategory ⥤ᵇ Y.toBasedCategory :=
  F.hom

/-- The underlying functor between the total categories. -/
abbrev toFunctor (F : X ⟶ Y) : X.total ⥤ Y.total :=
  toBasedFunctor F |>.toFunctor

/-- The compatibility of the underlying functor with the base projections. -/
abbrev comm (F : X ⟶ Y) : toFunctor F ⋙ Y.p = X.p :=
  toBasedFunctor F |>.w

/-- Build a morphism of categories cofibered in groupoids from a based functor over `C`. -/
def ofBasedFunctor
    (G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    X ⟶ Y :=
  Bicategory.InducedBicategory.mkHom G

/-- Projecting a morphism built by `ofBasedFunctor` recovers the supplied based functor. -/
@[simp]
theorem ofBasedFunctor_toBasedFunctor
    (G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    toBasedFunctor (ofBasedFunctor G) = G := rfl

/-- Reconstructing a morphism from its underlying based functor recovers the original morphism. -/
@[simp]
theorem toBasedFunctor_ofBasedFunctor (F : X ⟶ Y) :
    ofBasedFunctor (toBasedFunctor F) = F := rfl

/-- The underlying based natural transformation of a `2`-morphism. -/
abbrev toBasedNatTrans {F G : X ⟶ Y} (eta : F ⟶ G) :
    toBasedFunctor F ⟶ toBasedFunctor G :=
  eta.hom

/-- Build a `2`-morphism from a based natural transformation. -/
def ofBasedNatTrans {F G : X ⟶ Y}
    (eta : toBasedFunctor F ⟶ toBasedFunctor G) : F ⟶ G :=
  Bicategory.InducedBicategory.mkHom₂ eta

/-- Projecting a `2`-morphism built by `ofBasedNatTrans` recovers the supplied transformation. -/
@[simp]
theorem ofBasedNatTrans_toBasedNatTrans {F G : X ⟶ Y}
    (eta : toBasedFunctor F ⟶ toBasedFunctor G) :
    toBasedNatTrans (ofBasedNatTrans eta) = eta := rfl

/-- Rebundling the underlying based natural transformation recovers the original `2`-morphism. -/
@[simp]
theorem toBasedNatTrans_ofBasedNatTrans {F G : X ⟶ Y} (eta : F ⟶ G) :
    ofBasedNatTrans (toBasedNatTrans eta) = eta := rfl

/-- The ordinary natural transformation on total categories underlying a `2`-morphism. -/
abbrev toNatTrans {F G : X ⟶ Y} (eta : F ⟶ G) :
    toFunctor F ⟶ toFunctor G :=
  (toBasedNatTrans eta).toNatTrans

end CofiberedCategoryOver.Groupoids

end CategoryTheory
