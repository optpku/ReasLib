/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.LinearAlgebra.Matrix.Notation
public import ReasLib.AlgebraicGeometry.NumericalType
public import ReasLib.AlgebraicGeometry.NumericalType.MinusTwoIndex

/-!
# Seven-vertex fork configurations

The predicate `IsForkedSevenConfiguration` selects seven distinct vertices of a numerical
type with a common weight `w`. Vertices `0` through `5` form a chain, and vertex `6`
is attached to vertex `3`. The restricted intersection matrix has diagonal entries
`-2w`, entry `w` along each edge, and zero at the remaining off-diagonal positions.

At each selected vertex, the sum of the multiplicities of its neighbors in the fork
is at most twice its own multiplicity.
-/

@[expose] public section

namespace NumericalType

/-- The weighted forked configuration on seven ordered indices, with branch vertex `3`. -/
public structure IsForkedSevenConfiguration (T : NumericalType)
    (v : Fin 7 ↪ Fin T.n) : Prop where
  /-- All seven selected indices have the weight of the first selected index. -/
  weight_eq : T.weight ∘ v =
    ![T.weight (v 0), T.weight (v 0), T.weight (v 0), T.weight (v 0),
      T.weight (v 0), T.weight (v 0), T.weight (v 0)]
  /-- The restricted intersection matrix is the weighted forked matrix. -/
  intersection_eq : T.intersection.submatrix v v =
    ![![-(2 * (T.weight (v 0) : ℤ)), T.weight (v 0), 0, 0, 0, 0, 0],
      ![(T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
        T.weight (v 0), 0, 0, 0, 0],
      ![0, (T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
        T.weight (v 0), 0, 0, 0],
      ![0, 0, (T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
        T.weight (v 0), 0, T.weight (v 0)],
      ![0, 0, 0, (T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
        T.weight (v 0), 0],
      ![0, 0, 0, 0, (T.weight (v 0) : ℤ),
        -(2 * (T.weight (v 0) : ℤ)), 0],
      ![0, 0, 0, (T.weight (v 0) : ℤ), 0, 0,
        -(2 * (T.weight (v 0) : ℤ))]]
  /-- The multiplicity inequality at the left endpoint. -/
  leftEndpoint_le : T.multiplicity (v 1) ≤ 2 * T.multiplicity (v 0)
  /-- The multiplicity inequality at the second vertex. -/
  leftInner_le : T.multiplicity (v 0) + T.multiplicity (v 2) ≤
    2 * T.multiplicity (v 1)
  /-- The multiplicity inequality at the third vertex. -/
  leftBranch_le : T.multiplicity (v 1) + T.multiplicity (v 3) ≤
    2 * T.multiplicity (v 2)
  /-- The multiplicity inequality at the three-neighbor branch vertex. -/
  branch_le : T.multiplicity (v 2) + T.multiplicity (v 4) +
    T.multiplicity (v 6) ≤ 2 * T.multiplicity (v 3)
  /-- The multiplicity inequality at the fifth vertex. -/
  rightInner_le : T.multiplicity (v 3) + T.multiplicity (v 5) ≤
    2 * T.multiplicity (v 4)
  /-- The multiplicity inequality at the right endpoint. -/
  rightEndpoint_le : T.multiplicity (v 4) ≤ 2 * T.multiplicity (v 5)
  /-- The multiplicity inequality at the branch endpoint. -/
  branchEndpoint_le : T.multiplicity (v 3) ≤ 2 * T.multiplicity (v 6)

namespace IsForkedSevenConfiguration

end IsForkedSevenConfiguration

end NumericalType
