/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GeneralLinear.UpperTriangular.Quotient
public import ReasLib.AlgebraicGeometry.GeneralLinear.UpperTriangular.Invariants
public import ReasLib.AlgebraicGeometry.GeneralLinear.UpperTriangular.Smooth

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped AlgebraicGeometry CategoryTheory.MonObj MonoidalLeftAction

universe u

/- Example 39.23.1 (1): in the Zariski topology, the quotient sheaf `GL₂/B` is represented by
the projective line. -/

/- Example 39.23.1 (2): in the étale topology, the quotient sheaf `GL₂/B` is represented by
the projective line. -/

/- Example 39.23.1 (3): in the fppf topology, the quotient sheaf `GL₂/B` is represented by
the projective line. -/

/- Example 39.23.1 (4): the invariant regular functions are exactly the scalar functions from
the base field. -/

/- Example 39.23.1 (5): the source map of the action groupoid is smooth of relative dimension
three. -/

/- Example 39.23.1 (6): the target map of the action groupoid is smooth of relative dimension
three. -/

/- The closed subgroup in the quotient presentation is the upper-triangular subgroup of `GL₂`. -/

/- The object scheme of the quotient relation is `GL₂`. -/

/- The arrow scheme is canonically identified with `GL₂ ×ₖ B`. -/

