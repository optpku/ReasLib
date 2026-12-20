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
# Forked configurations on eight indices

The configuration selects eight distinct indices of a numerical type. Its
intersection graph is the path from `0` through `6`, with an extra leaf `7`
attached at `4`. All selected indices have a common weight. The restricted
intersection matrix has diagonal entries minus twice that weight and
off-diagonal entries equal to the weight on edges and zero elsewhere.
At each vertex, the sum of its neighbors' multiplicities is at most twice its
own multiplicity.
-/

@[expose] public section

namespace NumericalType

/-- The weighted forked configuration on eight ordered indices, with branch vertex `4`. -/
public structure IsForkedEightConfiguration (T : NumericalType)
    (v : Fin 8 ↪ Fin T.n) : Prop where
  /-- All eight selected indices have the weight of the first selected index. -/
  weight_eq : T.weight ∘ v =
    ![T.weight (v 0), T.weight (v 0), T.weight (v 0), T.weight (v 0),
      T.weight (v 0), T.weight (v 0), T.weight (v 0), T.weight (v 0)]
  /-- The restricted intersection matrix is the weighted forked matrix. -/
  intersection_eq : T.intersection.submatrix v v =
    ![![-(2 * (T.weight (v 0) : ℤ)), T.weight (v 0), 0, 0, 0, 0, 0, 0],
      ![(T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
        T.weight (v 0), 0, 0, 0, 0, 0],
      ![0, (T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
        T.weight (v 0), 0, 0, 0, 0],
      ![0, 0, (T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
        T.weight (v 0), 0, 0, 0],
      ![0, 0, 0, (T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
        T.weight (v 0), 0, T.weight (v 0)],
      ![0, 0, 0, 0, (T.weight (v 0) : ℤ),
        -(2 * (T.weight (v 0) : ℤ)), T.weight (v 0), 0],
      ![0, 0, 0, 0, 0, (T.weight (v 0) : ℤ),
        -(2 * (T.weight (v 0) : ℤ)), 0],
      ![0, 0, 0, 0, (T.weight (v 0) : ℤ), 0, 0,
        -(2 * (T.weight (v 0) : ℤ))]]
  /-- The multiplicity inequality at the left endpoint. -/
  leftEndpoint_le : T.multiplicity (v 1) ≤ 2 * T.multiplicity (v 0)
  /-- The multiplicity inequality at the second vertex. -/
  leftInner_le : T.multiplicity (v 0) + T.multiplicity (v 2) ≤
    2 * T.multiplicity (v 1)
  /-- The multiplicity inequality at the third vertex. -/
  leftMiddle_le : T.multiplicity (v 1) + T.multiplicity (v 3) ≤
    2 * T.multiplicity (v 2)
  /-- The multiplicity inequality at the fourth vertex. -/
  leftBranch_le : T.multiplicity (v 2) + T.multiplicity (v 4) ≤
    2 * T.multiplicity (v 3)
  /-- The multiplicity inequality at the three-neighbor branch vertex. -/
  branch_le : T.multiplicity (v 3) + T.multiplicity (v 5) +
    T.multiplicity (v 7) ≤ 2 * T.multiplicity (v 4)
  /-- The multiplicity inequality at the sixth vertex. -/
  rightInner_le : T.multiplicity (v 4) + T.multiplicity (v 6) ≤
    2 * T.multiplicity (v 5)
  /-- The multiplicity inequality at the right endpoint. -/
  rightEndpoint_le : T.multiplicity (v 5) ≤ 2 * T.multiplicity (v 6)
  /-- The multiplicity inequality at the branch endpoint. -/
  branchEndpoint_le : T.multiplicity (v 4) ≤ 2 * T.multiplicity (v 7)

namespace IsForkedEightConfiguration

end IsForkedEightConfiguration

end NumericalType
