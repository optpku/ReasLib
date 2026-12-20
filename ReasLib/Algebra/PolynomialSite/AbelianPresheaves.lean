/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import ReasLib.Algebra.PolynomialSite.Differentials
public import ReasLib.CategoryTheory.ObjectProperty.Over.Basic

/-!
# Additive presheaves on the polynomial site

Polynomial algebra augmentations carry the additive presheaves of source rings,
constant target rings, and untensored Kähler differentials.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace CommAlgCat.Over.Polynomial.Site

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The additive presheaf sending a polynomial augmentation to its source ring. -/
abbrev structureAbelianPresheaf : (Algebra.PolynomialSite A B)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (unopUnop (Algebra.PolynomialOver A B) ⋙
    ObjectProperty.Over.forgetDiagram (Algebra.isPolynomialOver A B) ⋙
      forget₂ (CommAlgCat A) CommRingCat) ⋙
    forget₂ CommRingCat RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat.{u}

/-- The constant additive presheaf with value the target ring of the polynomial site. -/
abbrev constantAbelianPresheaf : (Algebra.PolynomialSite A B)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  ((Functor.const (Algebra.PolynomialSite A B)ᵒᵖ).obj (CommRingCat.of B)) ⋙
    forget₂ CommRingCat RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat.{u}

variable {A B}

/-- The additive group of Kähler differentials of a polynomial augmentation over the base. -/
def kaehlerObj (X : Algebra.PolynomialOver A B) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (Ω[X.obj.left ⁄ A])

/-- The map on Kähler groups induced by a morphism of polynomial augmentations. -/
def kaehlerMap {X Y : Algebra.PolynomialOver A B} (f : X ⟶ Y) :
    kaehlerObj X ⟶ kaehlerObj Y :=
  AddCommGrpCat.ofHom
    (@KaehlerDifferential.map A A _ _ _ X.obj.left Y.obj.left
      _ _ _ (algebraOfHom f) _ _ (algebraOfHom_isScalarTower f) _ _).toAddMonoidHom

/-- The induced Kähler map sends a universal differential to the differential of its image. -/
theorem kaehlerMap_D {X Y : Algebra.PolynomialOver A B} (f : X ⟶ Y) (x : X.obj.left) :
    (kaehlerMap f).hom (KaehlerDifferential.D A X.obj.left x) =
      KaehlerDifferential.D A Y.obj.left (f.hom.left x) := by
  exact @KaehlerDifferential.map_D A A _ _ _ X.obj.left Y.obj.left
    _ _ _ (algebraOfHom f) _ _ (algebraOfHom_isScalarTower f) _ _ x

end CommAlgCat.Over.Polynomial.Site
