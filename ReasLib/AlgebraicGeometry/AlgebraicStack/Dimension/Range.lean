/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicStack.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Range of the dimension of an algebraic stack

A nonempty algebraic stack of finite type over a field has integer dimension.
The dimension of a locally Noetherian algebraic stack is an extended integer,
and is minus infinity exactly when its space of points is empty.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
