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
# Five-vertex fork configurations

The predicate `IsForkedFiveConfiguration` selects five distinct vertices of a numerical
type with a common weight `w`. The edges are `0–1`, `1–2`, `2–3`, and `2–4`.
The restricted intersection matrix has diagonal entries `-2w`, entry `w` along
each edge, and zero at the remaining off-diagonal positions.

At each selected vertex, the predicate requires the sum of its neighbors' multiplicities
in the fork to be at most twice its own multiplicity.
-/

@[expose] public section

namespace NumericalType

/-- The weighted five-vertex fork configuration, with branch vertex `2`. -/
public structure IsForkedFiveConfiguration (T : NumericalType)
    (v : Fin 5 ↪ Fin T.n) : Prop where
  /-- All five selected indices have the weight of the first selected index. -/
  weight_eq : T.weight ∘ v =
    ![T.weight (v 0), T.weight (v 0), T.weight (v 0),
      T.weight (v 0), T.weight (v 0)]
  /-- The restricted intersection matrix is the weighted five-vertex fork matrix. -/
  intersection_eq : T.intersection.submatrix v v =
    ![![-(2 * (T.weight (v 0) : ℤ)), T.weight (v 0), 0, 0, 0],
      ![(T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
        T.weight (v 0), 0, 0],
      ![0, (T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
        T.weight (v 0), T.weight (v 0)],
      ![0, 0, (T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)), 0],
      ![0, 0, (T.weight (v 0) : ℤ), 0, -(2 * (T.weight (v 0) : ℤ))]]
  /-- The multiplicity inequality at the left endpoint. -/
  leftEndpoint_le : T.multiplicity (v 1) ≤ 2 * T.multiplicity (v 0)
  /-- The multiplicity inequality at the second vertex. -/
  leftInner_le : T.multiplicity (v 0) + T.multiplicity (v 2) ≤
    2 * T.multiplicity (v 1)
  /-- The multiplicity inequality at the three-neighbor branch vertex. -/
  branch_le : T.multiplicity (v 1) + T.multiplicity (v 3) +
    T.multiplicity (v 4) ≤ 2 * T.multiplicity (v 2)
  /-- The multiplicity inequality at the first branch endpoint. -/
  firstBranchEndpoint_le : T.multiplicity (v 2) ≤ 2 * T.multiplicity (v 3)
  /-- The multiplicity inequality at the second branch endpoint. -/
  secondBranchEndpoint_le : T.multiplicity (v 2) ≤ 2 * T.multiplicity (v 4)

namespace IsForkedFiveConfiguration

end IsForkedFiveConfiguration

end NumericalType
