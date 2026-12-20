/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Inertia.lean
-/

module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.InducedCategory
public import ReasLib.CategoryTheory.Inertia.Category
import Mathlib.Tactic.CrossRefAttribute

/-! # Relative inertia

For `F : S ⥤ S'`, the relative inertia is the full subcategory of `Inertia S` on the objects
whose chosen automorphism maps to the identity. In particular, setting `F` equal to a projection
to the base gives inertia over that base.
-/

@[expose] public section

universe uC vC uS vS uS' vS'

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]
variable {S' : Type uS'} [Category.{vS'} S']

/-- An object of the relative inertia of `F : S ⥤ S'` is an inertia object whose automorphism
maps to the neutral automorphism under `F`. -/
@[stacks 034I]
def RelativeInertia (F : S ⥤ S') :=
  { X : Inertia S // F.mapAut X.obj X.aut = 1 }

/-- Construct a relative-inertia object from an inertia object satisfying the kernel condition. -/
def RelativeInertia.mk {F : S ⥤ S'} (toInertia : Inertia S)
    (mapAut_eq_one : F.mapAut toInertia.obj toInertia.aut = 1) : RelativeInertia F :=
  ⟨toInertia, mapAut_eq_one⟩

/-- The underlying inertia object. -/
abbrev RelativeInertia.toInertia {F : S ⥤ S'} (X : RelativeInertia F) : Inertia S := X.1

/-- The underlying object of relative inertia. -/
abbrev RelativeInertia.obj {F : S ⥤ S'} (X : RelativeInertia F) : S := X.toInertia.obj

/-- The chosen automorphism of a relative-inertia object. -/
abbrev RelativeInertia.aut {F : S ⥤ S'} (X : RelativeInertia F) : Aut X.obj :=
  X.toInertia.aut

/-- The chosen automorphism has neutral image. -/
theorem RelativeInertia.mapAut_eq_one {F : S ⥤ S'} (X : RelativeInertia F) :
    F.mapAut X.obj X.aut = 1 := X.2

attribute [stacks 034I "relative inertia underlying inertia field"] RelativeInertia.toInertia
attribute [stacks 034I "relative inertia kernel field"] RelativeInertia.mapAut_eq_one

namespace RelativeInertia

variable {F : S ⥤ S'}

/-- The chosen automorphism maps to the identity. -/
@[simp] theorem mapAut_hom (X : RelativeInertia F) :
    F.map X.aut.asIso.hom = 𝟙 (F.obj X.obj) :=
  congrArg (fun a : Aut (F.obj X.obj) => a.asIso.hom) X.mapAut_eq_one

/-- The inverse of the chosen automorphism also maps to the identity. -/
@[simp] theorem mapAut_inv (X : RelativeInertia F) :
    F.map X.aut.asIso.inv = 𝟙 (F.obj X.obj) :=
  congrArg (fun a : Aut (F.obj X.obj) => a.asIso.inv) X.mapAut_eq_one

end RelativeInertia

variable (F : S ⥤ S')

/-- The relative-inertia category is the full category induced from `Inertia S` by forgetting the
kernel proof. -/
instance RelativeInertia.category : Category (RelativeInertia F) :=
  inferInstanceAs
    (Category (InducedCategory (Inertia S) RelativeInertia.toInertia))

attribute [stacks 034I "relative inertia induced category"] RelativeInertia.category

/-- Build a relative-inertia morphism from an underlying arrow and its intertwining equation. -/
@[stacks 034I "construct a relative-inertia morphism"]
def RelativeInertia.homMk {X Y : RelativeInertia F} (f : X.obj ⟶ Y.obj)
    (naturality : X.aut.asIso.hom ≫ f = f ≫ Y.aut.asIso.hom) : X ⟶ Y :=
  InducedCategory.homMk (Inertia.homMk f naturality)

/-- The underlying arrow of a relative-inertia morphism. This transparent view hides only the
induced-category implementation layer. -/
@[stacks 034I "relative inertia underlying-arrow projection"]
abbrev RelativeInertia.hom {F : S ⥤ S'} {X Y : RelativeInertia F}
    (f : X ⟶ Y) : X.obj ⟶ Y.obj :=
  Inertia.hom f.hom

/-- Package an ambient isomorphism compatible with the chosen automorphisms as an isomorphism
of relative-inertia objects. The relative kernel proofs are inherited object properties and add
no new isomorphism data. -/
@[stacks 034I "construct a relative-inertia isomorphism"]
def RelativeInertia.isoMk {X Y : RelativeInertia F}
    (e : X.obj ≅ Y.obj)
    (naturality : X.aut.asIso.hom ≫ e.hom = e.hom ≫ Y.aut.asIso.hom) :
    X ≅ Y :=
  InducedCategory.isoMk (Inertia.isoMk e naturality)

/-- Forget only the relative kernel condition, retaining the inertia object. -/
@[stacks 034I "relative inertia to absolute inertia"]
def RelativeInertia.toInertiaFunctor : RelativeInertia F ⥤ Inertia S :=
  inducedFunctor RelativeInertia.toInertia

/-- Forget the automorphism from a relative-inertia object. -/
@[stacks 042H "abstract relative-inertia forgetful functor"]
def RelativeInertia.forget : RelativeInertia F ⥤ S :=
  RelativeInertia.toInertiaFunctor F ⋙ Inertia.forget S

/-- Project relative inertia to any category receiving the source category. -/
@[stacks 034I "abstract relative-inertia projection"]
def RelativeInertia.projection (p : S ⥤ C) : RelativeInertia F ⥤ C :=
  RelativeInertia.forget F ⋙ p

namespace RelativeInertia

variable {F : S ⥤ S'} {X Y Z : RelativeInertia F}

/-- The underlying arrow intertwines the two automorphisms. -/
@[reassoc] theorem hom.naturality (f : X ⟶ Y) :
    X.aut.asIso.hom ≫ hom f = hom f ≫ Y.aut.asIso.hom :=
  Inertia.hom.naturality f.hom

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : hom f = hom g) : f = g :=
  InducedCategory.hom_ext (Inertia.hom_ext _ _ h)

@[simp] theorem hom_id (X : RelativeInertia F) : hom (𝟙 X) = 𝟙 X.obj := rfl

@[simp] theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    hom (f ≫ g) = hom f ≫ hom g := rfl

@[simp] theorem forget_obj (X : RelativeInertia F) : (forget F).obj X = X.obj := rfl

@[simp] theorem forget_map (f : X ⟶ Y) : (forget F).map f = hom f := rfl

end RelativeInertia

end CategoryTheory
