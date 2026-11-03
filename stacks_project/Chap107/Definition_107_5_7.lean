/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.RelativeDimension
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open Bicategory
open scoped Bicategory

universe u

/- Definition 107.5.7: if `f : T ⟶ X` is a locally of finite type morphism
between locally Noetherian algebraic stacks, and `t ∈ |T|` is a point with
image `x ∈ |X|`, the relative dimension `dim_t(T_x)` is
`relativeDimensionAt f t`, equal to `dimensionAt t'` for a point `t'` of
`T ×_X Spec k` mapping to `t`. -/

