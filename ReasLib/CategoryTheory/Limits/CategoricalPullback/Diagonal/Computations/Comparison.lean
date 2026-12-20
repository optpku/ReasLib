/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Diagonal.ComparisonConstruction

/-!
# Readouts for the categorical-pullback diagonal comparison

This leaf contains projection, object, morphism, and structural-isomorphism formulas for
`CategoricalPullback.diagonalComparison`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped CategoricalPullback

namespace CategoryTheory.Limits.CategoricalPullback.DiagonalComparison

universe vA vB vC vD uA uB uC uD

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]
variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

variable (F : A ⥤ C) (G : B ⥤ C) (H : C ⥤ D)

/-- The two component isomorphisms defining the structural comparison satisfy compatibility. -/
theorem obj.iso.fac (X : F ⊡ G) :
    H.map (𝟙 (F.obj X.fst)) ≫ ((Δₚ H).obj (F.obj X.fst)).iso.hom =
      ((toDiagonal F G H).obj ((postcompose F G H).obj X)).iso.hom ≫
        H.map X.iso.inv := by
  change H.map (𝟙 _) ≫ 𝟙 _ =
    (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
      (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ H.map X.iso.hom ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
      𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ H.map X.iso.inv
  simp only [Category.id_comp, Category.comp_id, ← Functor.map_comp,
    Iso.hom_inv_id, Functor.map_id]

end CategoryTheory.Limits.CategoricalPullback.DiagonalComparison
