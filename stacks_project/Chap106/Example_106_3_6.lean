/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Reduction.Thickening
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

universe u

/- Example 106.3.6 (1): if `X'` is an algebraic stack, then `X'` is a thickening
of its reduction, recovered as `IsThickening (reductionι X')`. -/

/- Example 106.3.6 (2): if `i : X ⟶ X'` is a thickening of algebraic stacks,
then the reduced induced closed substacks agree after viewing the reduction of
`X` inside `X'` via `reductionι X ≫ i`. -/

/- Example 106.3.6 (3): equivalently, a thickening `i : X ⟶ X'` presents the
reduction of `X'` if and only if `X` is reduced. -/

