/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import ReasLib.CategoryTheory.Sites.Presheaf.Pullback
public import ReasLib.CategoryTheory.Fibered.Groupoids.Cech.Simplex

/-!
# The relative Čech complex of a 1-morphism of categories fibred in groupoids

The complex `K^•(f, F)` of abelian presheaves on `X` with terms
`f_{n,*} f_n⁻¹ F`, obtained from covering simplices by right Kan extension
along the apex functors and the alternating coface construction on the resulting
cosimplicial object.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology Functor
open scoped Bicategory Simplicial

noncomputable section

universe u v w vS wA

namespace CategoryTheory.FiberedCategoryOver.Groupoids.RelativeCech

open Cech

variable {C : Type u} [Category.{v} C]
variable {U X : FiberedCategoryOver.Groupoids.{u, v, w, vS} C}

/-- The `n`-th term of the relative Čech complex: `f_{n,*} f_n⁻¹ F`. -/
def term (f : U ⟶ X) (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{wA}) (n : SimplexCategory)
    [∀ G : (Simplex.Obj f n)ᵒᵖ ⥤ AddCommGrpCat.{wA},
      HasRightKanExtension (apexFunctor f n).op G] :
    X.totalᵒᵖ ⥤ AddCommGrpCat.{wA} :=
  (apexFunctor f n).op.ran.obj ((apexFunctor f n).op ⋙ F)

/-- Degree `n` of the relative Čech complex is `f_{n,*} f_n⁻¹ F`. -/
theorem term_eq (f : U ⟶ X) (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{wA}) (n : SimplexCategory)
    [∀ G : (Simplex.Obj f n)ᵒᵖ ⥤ AddCommGrpCat.{wA},
      HasRightKanExtension (apexFunctor f n).op G] :
    term f F n = (apexFunctor f n).op.ran.obj ((apexFunctor f n).op ⋙ F) :=
  rfl

variable {Y : FiberedCategoryOver.Groupoids.{u, v, w, vS} C}

/-- Inverse image of a complex of abelian presheaves along a 1-morphism. -/
def inverseImageComplex (e : Y ⟶ X) (K : CochainComplex (X.totalᵒᵖ ⥤ AddCommGrpCat.{wA}) ℕ) :
    CochainComplex (Y.totalᵒᵖ ⥤ AddCommGrpCat.{wA}) ℕ :=
  ((presheafInverseImage (toFunctor e) AddCommGrpCat.{wA}).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K

/-- Degree `n` of `inverseImageComplex e K` is the inverse image of the degree-`n` term. -/
theorem inverseImageComplex_X (e : Y ⟶ X)
    (K : CochainComplex (X.totalᵒᵖ ⥤ AddCommGrpCat.{wA}) ℕ) (n : ℕ) :
    (inverseImageComplex e K).X n =
      (presheafInverseImage (toFunctor e) AddCommGrpCat.{wA}).obj (K.X n) :=
  rfl

end CategoryTheory.FiberedCategoryOver.Groupoids.RelativeCech
