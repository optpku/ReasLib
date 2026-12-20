/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Cosimplicial homotopies of module presheaves

For a presheaf of modules over a cosimplicial ring, `PresheafOfModules.CosimplicialHomotopy`
assigns an endomorphism of the degree-`n` module to each `n`-simplex of the standard simplicial
interval `Δ[1]`. The constant zero and one simplices recover the two prescribed presheaf
endomorphisms. The indexed maps commute with the presheaf structure maps after restriction of
scalars, with the interval simplex pulled back along the corresponding simplex-category morphism.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

universe u

namespace PresheafOfModules

/-- A scalar-compatible, simplex-indexed homotopy between endomorphisms of a
presheaf of modules over a cosimplicial ring. -/
structure CosimplicialHomotopy
    {R : (SimplexCategoryᵒᵖ)ᵒᵖ ⥤ RingCat.{u}}
    (M : PresheafOfModules R) (a b : M ⟶ M) where
  /-- The module map indexed by a simplex of the standard interval. -/
  hom {n : SimplexCategory} (α : (Δ[1] : SSet.{0}).obj (op n)) :
    M.obj (op (op n)) ⟶ M.obj (op (op n))
  /-- Evaluation at the constant zero simplex is the first endpoint. -/
  zero_endpoint (n : SimplexCategory) :
    hom (SSet.stdSimplex.const 1 0 (op n)) = a.app (op (op n))
  /-- Evaluation at the constant one simplex is the second endpoint. -/
  one_endpoint (n : SimplexCategory) :
    hom (SSet.stdSimplex.const 1 1 (op n)) = b.app (op (op n))
  /-- The indexed module maps are natural with scalar restriction. -/
  naturality {n₁ n₂ : SimplexCategory} (σ : n₁ ⟶ n₂)
      (α : (Δ[1] : SSet).obj (op n₂)) :
    M.map (op (op σ) : op (op n₁) ⟶ op (op n₂)) ≫
        (ModuleCat.restrictScalars _).map (hom α) =
      hom ((Δ[1] : SSet).map σ.op α) ≫
        M.map (op (op σ) : op (op n₁) ⟶ op (op n₂))

variable {R : (SimplexCategoryᵒᵖ)ᵒᵖ ⥤ RingCat.{u}}
variable {M : PresheafOfModules R} {a b : M ⟶ M}

end PresheafOfModules
