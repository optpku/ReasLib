/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation
public import ReasLib.CategoryTheory.Limits.Over.Products

/-!
# Change of base for scheme pre-relations

Scheme pre-relations can be viewed over a new base or pulled back along a base morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

end AlgebraicGeometry.Scheme.PreRelation
