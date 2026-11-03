/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Reduction
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Thickening

/-!
# Reduction inclusions as thickenings of algebraic stacks

The canonical closed immersion from the reduction of an algebraic stack is a
thickening. A thickening of algebraic stacks identifies reduced induced closed
substacks, and presents the ambient reduction if and only if its source is
reduced.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace IsThickening

end IsThickening

end AlgebraicGeometry.AlgebraicStack
