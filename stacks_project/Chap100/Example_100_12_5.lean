/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension.Quotient

/-!
# Dimension of quotient stacks

The dimension of `[X / G]` for finite-type schemes over a field is
`dim X - dim G`. In particular `dim (BG) = -dim G` may be negative.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Example 100.12.5: the dimension of the quotient stack of a finite-type scheme
by a finite-type group scheme over a field is the difference of their dimensions. -/

end AlgebraicGeometry.AlgebraicStack
