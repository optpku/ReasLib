/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Induced

/-!
# Scheme and algebraic-space points of an algebraic stack

A scheme point of a slice, or a point of an algebraic space, determines a point
of the associated algebraic stack. Smooth charts through a stack point are
compared by these induced maps on `|X|`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace FieldValuedPoint.Equivalent

end FieldValuedPoint.Equivalent

namespace Points

end Points

end AlgebraicGeometry.AlgebraicStack
