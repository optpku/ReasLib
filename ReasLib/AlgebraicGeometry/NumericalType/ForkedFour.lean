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
# Forked configurations on four indices

A four-vertex fork consists of one central index and three leaves of the same
weight. In the restricted intersection matrix, each self-intersection is minus
twice the common weight, each center-to-leaf intersection is the common weight,
and the leaves have zero pairwise intersection. The multiplicity inequalities
bound the sum at the leaves by twice the central multiplicity and bound the
central multiplicity by twice each leaf multiplicity.
-/

@[expose] public section

namespace NumericalType

/-- The weighted four-vertex fork configuration, with central vertex `0`. -/
public structure IsForkedFourConfiguration (T : NumericalType)
    (v : Fin 4 ↪ Fin T.n) : Prop where
  /-- All four selected indices have the weight of the central index. -/
  weight_eq : T.weight ∘ v =
    ![T.weight (v 0), T.weight (v 0), T.weight (v 0), T.weight (v 0)]
  /-- The restricted intersection matrix is the weighted four-vertex fork matrix. -/
  intersection_eq : T.intersection.submatrix v v =
    ![![-(2 * (T.weight (v 0) : ℤ)), T.weight (v 0), T.weight (v 0),
        T.weight (v 0)],
      ![(T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)), 0, 0],
      ![(T.weight (v 0) : ℤ), 0, -(2 * (T.weight (v 0) : ℤ)), 0],
      ![(T.weight (v 0) : ℤ), 0, 0, -(2 * (T.weight (v 0) : ℤ))]]
  /-- The sum of the leaf multiplicities is at most twice the central multiplicity. -/
  branch_le : T.multiplicity (v 1) + T.multiplicity (v 2) +
    T.multiplicity (v 3) ≤ 2 * T.multiplicity (v 0)
  /-- The central multiplicity is at most twice the first leaf multiplicity. -/
  firstLeaf_le : T.multiplicity (v 0) ≤ 2 * T.multiplicity (v 1)
  /-- The central multiplicity is at most twice the second leaf multiplicity. -/
  secondLeaf_le : T.multiplicity (v 0) ≤ 2 * T.multiplicity (v 2)
  /-- The central multiplicity is at most twice the third leaf multiplicity. -/
  thirdLeaf_le : T.multiplicity (v 0) ≤ 2 * T.multiplicity (v 3)

namespace IsForkedFourConfiguration

set_option linter.defProp false in
/-- Construct a four-vertex fork configuration from its displayed conditions. -/
public def ofConditions {T : NumericalType} {v : Fin 4 ↪ Fin T.n}
    (weight_eq : T.weight ∘ v =
      ![T.weight (v 0), T.weight (v 0), T.weight (v 0), T.weight (v 0)])
    (intersection_eq : T.intersection.submatrix v v =
      ![![-(2 * (T.weight (v 0) : ℤ)), T.weight (v 0), T.weight (v 0),
          T.weight (v 0)],
        ![(T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)), 0, 0],
        ![(T.weight (v 0) : ℤ), 0, -(2 * (T.weight (v 0) : ℤ)), 0],
        ![(T.weight (v 0) : ℤ), 0, 0, -(2 * (T.weight (v 0) : ℤ))]])
    (branch_le : T.multiplicity (v 1) + T.multiplicity (v 2) +
      T.multiplicity (v 3) ≤ 2 * T.multiplicity (v 0))
    (firstLeaf_le : T.multiplicity (v 0) ≤ 2 * T.multiplicity (v 1))
    (secondLeaf_le : T.multiplicity (v 0) ≤ 2 * T.multiplicity (v 2))
    (thirdLeaf_le : T.multiplicity (v 0) ≤ 2 * T.multiplicity (v 3)) :
    IsForkedFourConfiguration T v :=
  ⟨weight_eq, intersection_eq, branch_le, firstLeaf_le, secondLeaf_le, thirdLeaf_le⟩

end IsForkedFourConfiguration

namespace IsForkedFourConfiguration

end IsForkedFourConfiguration

end NumericalType
