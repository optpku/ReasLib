/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Spaces
public import ReasLib.CategoryTheory.Sites.Product

/-!
# Degree components of sheaves on a constant simplicial Zariski site

For a topological space `X`, sheaves on the product site
`SimplexCategoryᵒᵖ × Opens X` with coverings in the second factor restrict
along `Prod.sectR n` to ordinary Zariski sheaves `F_n`, assembled into a
cosimplicial sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace
open scoped Simplicial

noncomputable section

universe u v w

namespace CategoryTheory.ConstantSimplicialSpace

variable {X : Type u} [TopologicalSpace X]
variable {A : Type w} [Category.{v} A]

end CategoryTheory.ConstantSimplicialSpace
