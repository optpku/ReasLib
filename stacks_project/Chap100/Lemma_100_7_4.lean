/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.GermProperty
import StacksCheckRecall

/-!
# Smooth-local germ properties of algebraic stacks at a point

A property of scheme germs that is smooth local may be tested on any, or some,
smooth morphism to an algebraic stack from a scheme or from an algebraic space
through a fixed point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 100.7.4: let `P` be a smooth-local property of scheme germs, let `X`
be an algebraic stack, and let `x` be a point of `X`. The following four conditions
are equivalent: `P` holds at every smooth scheme chart through `x`; it holds at
some smooth scheme chart through `x`; every smooth algebraic-space chart through
`x` has property `P` at its source point; and some smooth algebraic-space chart
through `x` has property `P` at its source point. If `X` is representable by a
scheme, these conditions recover `P` at the corresponding scheme point. If `X`
is an algebraic space, they recover its étale-local germ property at `x`. -/

/- let `P` be a smooth-local property of scheme germs, let `X`
be an algebraic stack, and let `x` be a point of `X`. There exists a smooth
scheme chart through `x` with property `P` if and only if there exists a smooth
algebraic-space chart through `x` on which the source has property `P`. -/

/- let `P` be a smooth-local property of scheme germs, let `X`
be an algebraic stack, and let `x` be a point of `X`. There exists a smooth
algebraic-space chart through `x` on which the source has property `P` if and
only if every smooth algebraic-space chart through `x` has property `P` on the
source. -/

/- if `X` is a scheme `U` over `S` and `u` is a point of `U`,
then `existsSmoothAt P (GroupoidsOver.slice U) (Points.ofSlice u)` is equivalent
to `P U.left u`. -/

/- if `X` is an algebraic space `F` over `S` and `x` is a
point of `F`, then `existsSmoothAt P F.toGroupoids (Points.ofAlgebraicSpace x)`
is equivalent to `F` having property `P` at `x`. -/

/- If `U` is a scheme over `S` and `u` is a point of `U`, then every smooth
scheme chart of `GroupoidsOver.slice U` through `ofSlice u` has property `P` if
and only if `P` holds at `(U.left, u)`. -/

/- The smooth-local germ criterion at a point transports along an equivalence
to a scheme slice. -/

end AlgebraicGeometry.AlgebraicStack
