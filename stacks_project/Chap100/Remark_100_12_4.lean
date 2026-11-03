/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension.Range
import StacksCheckRecall

/-!
# Dimension of a locally Noetherian algebraic stack: value range

A nonempty algebraic stack of finite type over a field has integer dimension.
In general the dimension of a locally Noetherian algebraic stack takes values
in the extended integers, and equals `⊥` exactly on the empty stack.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Remark 100.12.4: a nonempty algebraic stack of finite type over a field has
integer dimension. Every locally Noetherian algebraic stack has dimension in
the extended integers, and its dimension is minus infinity exactly when its
space of points is empty. -/

end AlgebraicGeometry.AlgebraicStack
