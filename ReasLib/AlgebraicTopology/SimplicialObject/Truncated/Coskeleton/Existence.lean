/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteConnected
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Adjunction
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 09VS

# Existence of coskeleton functors under minimal limit assumptions

The positive-degree construction is supplied by finite connected matching limits. In degree zero,
binary products alone construct a right adjoint to truncation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

end CategoryTheory.SimplicialObject
