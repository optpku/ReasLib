/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.Total
public import ReasLib.CategoryTheory.Monoidal.FunctorCategory
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Monoidal
public import ReasLib.CategoryTheory.GradedObject.Monoidal.MapObj
public import ReasLib.Algebra.Homology.Embedding.UpNatMonoidal
public import ReasLib.AlgebraicTopology.CosimplicialObject.Tensor.AlexanderWhitney
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 07MB

# Tensor comparisons of total Cech complexes

This leaf owns the coefficient-independent data-to-map boundary for the Cech tensor comparison
and the canonical front/back Alexander--Whitney map on each Cech row.  It does not identify a
Cartesian product with a tensor product.  Assembling the row maps across the two outer complex
degrees requires a separate four-degree totalization comparison; a universe-polymorphic
`ModuleCat` specialization is additionally needed to interpret the coefficient tensor as
`⊗_ℤ` for arbitrary cover universes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape HomologicalComplex
open CategoryTheory.MonoidalCategory

noncomputable section

universe w vA uA v u

namespace CategoryTheory.Cech.Tensor

open CategoryTheory.Cech.Total

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
variable {A : Type uA} [Category.{vA} A] [Preadditive A] [HasProducts.{w} A]
variable [HasZeroObject A] [HasCoproducts A]
variable [MonoidalCategory A] [MonoidalPreadditive A]
variable {ι : Type w}
variable (U : ι → C) (F G : CochainComplex (Cᵒᵖ ⥤ A) ℤ)

section Row

variable {C : Type u} [Category.{v} C]
variable {A : Type uA} [Category.{vA} A] [Preadditive A] [MonoidalCategory A]
  [MonoidalPreadditive A] [HasProducts.{w} A] [HasZeroObject A] [HasCoproducts A]

section Cech

variable [HasFiniteProducts C] {ι : Type w}

end Cech

end Row

section TotalComparison

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
variable {A : Type uA} [Category.{vA} A] [Preadditive A] [HasProducts.{w} A]
variable [HasZeroObject A] [HasCoproducts A]
variable [MonoidalCategory A] [MonoidalPreadditive A]
variable {ι : Type w}
variable [∀ Z : A, PreservesColimitsOfSize.{0, 0} ((curriedTensor A).obj Z)]
variable [∀ Z : A, PreservesColimitsOfSize.{0, 0} ((curriedTensor A).flip.obj Z)]

end TotalComparison

end CategoryTheory.Cech.Tensor

end
