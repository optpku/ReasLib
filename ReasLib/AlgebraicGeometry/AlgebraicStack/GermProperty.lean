/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GermProperty
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GermProperty
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Comparison

/-!
# Smooth-local germ transfer at a point of an algebraic stack

A smooth-local property of scheme germs may be tested on smooth morphisms from
schemes or algebraic spaces through a fixed point of an algebraic stack: the
“for any chart” and “for some chart” conditions are the basic predicates.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace existsSmoothAt

end existsSmoothAt

namespace forallSmoothAt

end forallSmoothAt

namespace existsSmoothSpaceAt

end existsSmoothSpaceAt

namespace forallSmoothSpaceAt

end forallSmoothSpaceAt

namespace hasSmoothLocalAt

end hasSmoothLocalAt

end AlgebraicGeometry.AlgebraicStack
