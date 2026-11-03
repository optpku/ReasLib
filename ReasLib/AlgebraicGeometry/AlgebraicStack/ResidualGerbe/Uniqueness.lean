/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ResidualGerbe

/-!
# Uniqueness and factorization of residual gerbes

Residual gerbes at the same point are equivalent over the ambient algebraic
stack. Monomorphisms from reduced locally Noetherian singleton stacks factor
through the canonical residual gerbe by an equivalence.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.IsResidualGerbe

end AlgebraicGeometry.AlgebraicStack.IsResidualGerbe
