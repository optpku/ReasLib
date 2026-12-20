/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.SheafHom

/-!
# Internal Hom of abelian sheaves
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
/-- The additive restriction map on presheaf Hom over slices. -/
def abelianSheafHom_restrict (A B : Sheaf J AddCommGrpCat.{max w u v})
    {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    ((CategoryTheory.Over.forget X.unop).op ⋙ A.obj ⟶ (CategoryTheory.Over.forget X.unop).op ⋙ B.obj) →+
      ((CategoryTheory.Over.forget Y.unop).op ⋙ A.obj ⟶ (CategoryTheory.Over.forget Y.unop).op ⋙ B.obj) where
  toFun α := Functor.whiskerLeft (CategoryTheory.Over.map f.unop).op α
  map_zero' := ((Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Over.map f.unop).op).map_zero _ _
  map_add' := fun _ _ ↦ ((Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Over.map f.unop).op).map_add

variable [J.HasSheafCompose (forget AddCommGrpCat.{max w u v})]

/-- The additive precomposition map on local Hom groups. -/
def abelianSheafHom_precomp
    (A A' B : Sheaf J AddCommGrpCat.{max w u v}) (f : A' ⟶ A) (X : Cᵒᵖ) :
    ((CategoryTheory.Over.forget X.unop).op ⋙ A.obj ⟶ (CategoryTheory.Over.forget X.unop).op ⋙ B.obj) →+
      ((CategoryTheory.Over.forget X.unop).op ⋙ A'.obj ⟶ (CategoryTheory.Over.forget X.unop).op ⋙ B.obj) where
  toFun φ := Functor.whiskerLeft (CategoryTheory.Over.forget X.unop).op f.hom ≫ φ
  map_zero' := Limits.comp_zero
  map_add' := fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _

end CategoryTheory
