/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.FiberDimension
import StacksCheckRecall

/-!
# Well-definedness of relative dimension for space-to-stack morphisms

Representing fibres give the same dimension, and for algebraic-space targets
this dimension agrees with the algebraic-space fibre dimension.
-/

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Remark 107.5.3 (1): the dimension at a representing fibre is independent
of the field-valued representative, fibre model, and lifted point. -/

/- Remark 107.5.3 (2): for an algebraic-space target, the dimension at a
representing fibre agrees with its algebraic-space relative dimension. -/

end AlgebraicGeometry.AlgebraicStack
