/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.Image
public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images

/-!
# Rowwise homology objects of a double complex

Evaluation at a row commutes canonically with cycles, differential images, and homology.  This
file packages those comparison isomorphisms and the maps induced by a morphism into a row of a
double complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u w₁ w₂

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I₁ : Type w₁} {I₂ : Type w₂} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}

/-- Cycles of a row are canonically the corresponding component of the cycles complex. -/
noncomputable def rowCyclesIso (D : HomologicalComplex₂ C c₁ c₂) (i : I₁) (q : I₂) :
    ((HomologicalComplex₂.flip D).X q).cycles i ≅ (D.cycles i).X q :=
  (D.sc i).mapCyclesIso (HomologicalComplex.eval C c₂ q)

/-- The image of a differential in a row is canonically the corresponding component of the
image complex. -/
noncomputable def rowImageIso (D : HomologicalComplex₂ C c₁ c₂) (i j : I₁) (q : I₂) :
    image (((HomologicalComplex₂.flip D).X q).d i j) ≅ (image (D.d i j)).X q := by
  exact @image.eqToIso C _ _ _
      (((HomologicalComplex₂.flip D).X q).d i j)
      ((HomologicalComplex.eval C c₂ q).map (D.d i j))
      (HasImages.has_image (C := C) _) (HasImages.has_image (C := C) _)
      ((HomologicalComplex₂.flip_X_d D q i j).trans
        (HomologicalComplex.eval_map C c₂ q (D.d i j)).symm) ≪≫
    CategoryTheory.PreservesImage.iso
      (HomologicalComplex.eval C c₂ q) (D.d i j) ≪≫
    (eqToIso (HomologicalComplex.eval_obj C c₂ q (image (D.d i j))) :
      (HomologicalComplex.eval C c₂ q).obj (image (D.d i j)) ≅
        (image (D.d i j)).X q)

/-- Homology of a row is canonically the corresponding component of the homology complex. -/
noncomputable def rowHomologyIso (D : HomologicalComplex₂ C c₁ c₂) (i : I₁) (q : I₂) :
    ((HomologicalComplex₂.flip D).X q).homology i ≅ (D.homology i).X q :=
  (D.sc i).mapHomologyIso (HomologicalComplex.eval C c₂ q)

/-- The map on cycles induced by a morphism from a complex to a row of a double complex. -/
noncomputable def rowCyclesMap (D : HomologicalComplex₂ C c₁ c₂)
    {K : HomologicalComplex C c₁} {q : I₂}
    (φ : K ⟶ (HomologicalComplex₂.flip D).X q) (i : I₁) :
    K.cycles i ⟶ (D.cycles i).X q :=
  HomologicalComplex.cyclesMap φ i ≫ (D.rowCyclesIso i q).hom

/-- The map on differential images induced by a morphism from a complex to a row of a double
complex. -/
noncomputable def rowImageMap (D : HomologicalComplex₂ C c₁ c₂)
    {K : HomologicalComplex C c₁} {q : I₂}
    (φ : K ⟶ (HomologicalComplex₂.flip D).X q) (i j : I₁) :
    image (K.d i j) ⟶ (image (D.d i j)).X q :=
  HomologicalComplex.imageMap φ i j ≫ (D.rowImageIso i j q).hom

/-- The map on homology induced by a morphism from a complex to a row of a double complex. -/
noncomputable def rowHomologyMap (D : HomologicalComplex₂ C c₁ c₂)
    {K : HomologicalComplex C c₁} {q : I₂}
    (φ : K ⟶ (HomologicalComplex₂.flip D).X q) (i : I₁) :
    K.homology i ⟶ (D.homology i).X q :=
  HomologicalComplex.homologyMap φ i ≫ (D.rowHomologyIso i q).hom

end HomologicalComplex
