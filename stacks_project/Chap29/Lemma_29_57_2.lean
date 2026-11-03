/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDegree.FieldValuedPoint

open CategoryTheory Limits
open AlgebraicGeometry
open scoped BigOperators

universe u

/- Lemma 29.57.2: for a scheme morphism `f` and a natural number `n`, the fibre degrees of `f`
are bounded by `n` if and only if every pullback along a field-valued point is finite of degree
at most `n`. -/

/- The same uniform field-valued-point hypothesis implies universal boundedness of the fibres. -/

/- A fibre-degree bound also bounds the number of points in every field-valued pullback. -/

/- For an exhaustive finite set of pullback points, the sum of their residue degrees is bounded
by the same fibre-degree bound. -/

