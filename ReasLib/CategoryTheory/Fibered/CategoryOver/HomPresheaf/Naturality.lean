/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Choice.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Coherence
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.StrongTrans
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Pseudofunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of fiberwise Hom-presheaf maps

This file gives the `2`-cell, endpoint, owner-isomorphism, and equivalence API
for `FiberedCategoryOver.Hom.presheafHomMap`.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

namespace FiberedCategoryOver.Hom

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, uS, vS} C}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem presheafHomMap_conjugation
    {A B D E : Type uS} [Category.{vS} A] [Category.{vS} B]
    [Category.{vS} D] [Category.{vS} E]
    {R : A ⥤ B} {S : D ⥤ E} {H : B ⥤ E} {K : A ⥤ D}
    (e : R ⋙ H ≅ K ⋙ S) {x₁ x₂ y₁ y₂ : A}
    (ex : x₁ ≅ x₂) (ey : y₁ ≅ y₂) (δ : R.obj x₁ ⟶ R.obj y₁) :
    e.inv.app x₂ ≫ H.map (R.map ex.inv ≫ δ ≫ R.map ey.hom) ≫ e.hom.app y₂ =
      S.map (K.map ex.inv) ≫ (e.inv.app x₁ ≫ H.map δ ≫ e.hom.app y₁) ≫
        S.map (K.map ey.hom) := by
  have hx : e.inv.app x₂ ≫ H.map (R.map ex.inv) =
      S.map (K.map ex.inv) ≫ e.inv.app x₁ := (e.inv.naturality ex.inv).symm
  have hy : H.map (R.map ey.hom) ≫ e.hom.app y₂ =
      e.hom.app y₁ ≫ S.map (K.map ey.hom) := e.hom.naturality ey.hom
  simp only [Functor.map_comp]
  calc
    _ = (e.inv.app x₂ ≫ H.map (R.map ex.inv)) ≫ H.map δ ≫
        (H.map (R.map ey.hom) ≫ e.hom.app y₂) := by simp only [Category.assoc]
    _ = (S.map (K.map ex.inv) ≫ e.inv.app x₁) ≫ H.map δ ≫
        (e.hom.app y₁ ≫ S.map (K.map ey.hom)) := by rw [hx, hy]
    _ = _ := by simp only [Category.assoc]

private theorem presheafHomMap_intertwine {E : Type uS} [Category.{vS} E]
    {a b c d a' b' c' d' : E}
    (ex : a ≅ b) (ey : c ≅ d) (ex' : a' ≅ b') (ey' : c' ≅ d')
    {f : a ⟶ c} {g : a' ⟶ c'} {tx : a ⟶ a'} {ty : c ⟶ c'}
    {p : b ⟶ b'} {q : d ⟶ d'}
    (hf : f ≫ ty = tx ≫ g)
    (hx : tx ≫ ex'.hom = ex.hom ≫ p)
    (hy : ty ≫ ey'.hom = ey.hom ≫ q) :
    (ex.inv ≫ f ≫ ey.hom) ≫ q = p ≫ (ex'.inv ≫ g ≫ ey'.hom) := by
  have hleft : ex.inv ≫ tx = p ≫ ex'.inv := by
    apply (cancel_mono ex'.hom).1
    rw [Category.assoc, hx]
    simp
  calc
    _ = ex.inv ≫ (f ≫ ty) ≫ ey'.hom := by simp only [Category.assoc, hy]
    _ = (ex.inv ≫ tx) ≫ g ≫ ey'.hom := by rw [hf]; simp [Category.assoc]
    _ = _ := by rw [hleft]; simp [Category.assoc]

end FiberedCategoryOver.Hom

end CategoryTheory
