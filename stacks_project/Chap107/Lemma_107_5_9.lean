/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.RelativeDimension
import StacksCheckRecall

/-!
# Base-change invariance of relative dimension

In a Cartesian square of locally Noetherian algebraic stacks whose vertical
arrows are locally of finite type, the relative dimension at a point is
unchanged by base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 107.5.9: Suppose given a Cartesian square of morphisms of locally
Noetherian algebraic stacks in which the vertical morphisms are locally of
finite type. If `t'` is a point of `|T'|`, with images `t = Points.map g' t'`,
`x' = Points.map f' t'`, and `x = Points.map f t` in `|T|`, `|X'|`, and `|X|`
respectively, then `relativeDimensionAt f' t' = relativeDimensionAt f t`. -/

end AlgebraicGeometry.AlgebraicStack
