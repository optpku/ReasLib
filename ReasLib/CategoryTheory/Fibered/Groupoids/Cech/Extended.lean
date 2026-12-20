/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import ReasLib.Algebra.Homology.Homotopy.Contractible
public import ReasLib.CategoryTheory.Fibered.Groupoids.Cech.Complex
public import ReasLib.CategoryTheory.Fibered.Groupoids.UnderlyingFunctorIso

/-!
# The extended Čech complex of a morphism of categories fibred in groupoids

The canonical coaugmentation of the Čech complex places global sections of the
target in degree zero. A section up to two-isomorphism induces an extra
degeneracy on covering simplices and makes the extended complex contractible.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology
open scoped Bicategory Simplicial

noncomputable section

universe u v w vS wA

namespace CategoryTheory.FiberedCategoryOver.Groupoids.Cech

section ExtraSimplex

variable {C : Type u} [Category.{v} C]
variable {U X : FiberedCategoryOver.Groupoids.{u, v, w, vS} C}

/-- The vertices obtained by appending the image under a section of the apex
to the original vertices of a covering simplex. -/
def extraSimplexVertices {f : U ⟶ X} (s : X ⟶ U) {n : SimplexCategory}
    (P : Simplex.Obj f n) : Fin (n.len + 2) → U.total :=
  Fin.snoc P.vertices ((toFunctor s).obj P.apex)

/-- Appending a vertex preserves the original vertices on `Fin.castSucc`. -/
theorem extraSimplexVertices_castSucc {f : U ⟶ X} (s : X ⟶ U)
    {n : SimplexCategory} (P : Simplex.Obj f n) (i : Fin (n.len + 1)) :
    extraSimplexVertices s P i.castSucc = P.vertices i :=
  Fin.snoc_castSucc _ _ _

/-- The appended vertex is the image of the apex under the section. -/
theorem extraSimplexVertices_last {f : U ⟶ X} (s : X ⟶ U)
    {n : SimplexCategory} (P : Simplex.Obj f n) :
    extraSimplexVertices s P (Fin.last (n.len + 1)) = (toFunctor s).obj P.apex :=
  Fin.snoc_last _ _

end ExtraSimplex

section Extended

variable {C : Type u} [Category.{v} C]
variable {U X : FiberedCategoryOver.Groupoids.{u, v, max w vS, vS} C}

end Extended

end CategoryTheory.FiberedCategoryOver.Groupoids.Cech
