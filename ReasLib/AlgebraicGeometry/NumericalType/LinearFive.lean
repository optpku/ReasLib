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
# Linear configurations on five indices

`NumericalType.IsLinearFiveConfiguration` describes three weighted chains on
five selected components. The weights are uniform along the chain or differ
by a factor of two at the last component. The predicate specifies the
intersection submatrix and the multiplicity inequalities for each case.
-/

@[expose] public section

namespace NumericalType

/-- The three possible weighted linear configurations obtained by restricting a
numerical type to five ordered indices. -/
public def IsLinearFiveConfiguration (T : NumericalType) (v : Fin 5 ↪ Fin T.n) : Prop :=
  (T.weight ∘ v =
      ![T.weight (v 0), T.weight (v 0), T.weight (v 0),
        T.weight (v 0), T.weight (v 0)] ∧
    T.intersection.submatrix v v =
      ![![-(2 * (T.weight (v 0) : ℤ)), T.weight (v 0), 0, 0, 0],
        ![(T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
          T.weight (v 0), 0, 0],
        ![0, (T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
          T.weight (v 0), 0],
        ![0, 0, (T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
          T.weight (v 0)],
        ![0, 0, 0, (T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ))]] ∧
    2 * T.multiplicity (v 0) ≥ T.multiplicity (v 1) ∧
    2 * T.multiplicity (v 1) ≥ T.multiplicity (v 0) + T.multiplicity (v 2) ∧
    2 * T.multiplicity (v 2) ≥ T.multiplicity (v 1) + T.multiplicity (v 3) ∧
    2 * T.multiplicity (v 3) ≥ T.multiplicity (v 2) + T.multiplicity (v 4) ∧
    2 * T.multiplicity (v 4) ≥ T.multiplicity (v 3)) ∨
  (T.weight ∘ v =
      ![T.weight (v 0), T.weight (v 0), T.weight (v 0),
        T.weight (v 0), 2 * T.weight (v 0)] ∧
    T.intersection.submatrix v v =
      ![![-(2 * (T.weight (v 0) : ℤ)), T.weight (v 0), 0, 0, 0],
        ![(T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
          T.weight (v 0), 0, 0],
        ![0, (T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
          T.weight (v 0), 0],
        ![0, 0, (T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
          2 * (T.weight (v 0) : ℤ)],
        ![0, 0, 0, 2 * (T.weight (v 0) : ℤ),
          -(4 * (T.weight (v 0) : ℤ))]] ∧
    2 * T.multiplicity (v 0) ≥ T.multiplicity (v 1) ∧
    2 * T.multiplicity (v 1) ≥ T.multiplicity (v 0) + T.multiplicity (v 2) ∧
    2 * T.multiplicity (v 2) ≥ T.multiplicity (v 1) + T.multiplicity (v 3) ∧
    2 * T.multiplicity (v 3) ≥ T.multiplicity (v 2) + 2 * T.multiplicity (v 4) ∧
    2 * T.multiplicity (v 4) ≥ T.multiplicity (v 3)) ∨
  (T.weight ∘ v =
      ![2 * T.weight (v 4), 2 * T.weight (v 4), 2 * T.weight (v 4),
        2 * T.weight (v 4), T.weight (v 4)] ∧
    T.intersection.submatrix v v =
      ![![-(4 * (T.weight (v 4) : ℤ)), 2 * (T.weight (v 4) : ℤ), 0, 0, 0],
        ![2 * (T.weight (v 4) : ℤ), -(4 * (T.weight (v 4) : ℤ)),
          2 * (T.weight (v 4) : ℤ), 0, 0],
        ![0, 2 * (T.weight (v 4) : ℤ), -(4 * (T.weight (v 4) : ℤ)),
          2 * (T.weight (v 4) : ℤ), 0],
        ![0, 0, 2 * (T.weight (v 4) : ℤ), -(4 * (T.weight (v 4) : ℤ)),
          2 * (T.weight (v 4) : ℤ)],
        ![0, 0, 0, 2 * (T.weight (v 4) : ℤ),
          -(2 * (T.weight (v 4) : ℤ))]] ∧
    2 * T.multiplicity (v 0) ≥ T.multiplicity (v 1) ∧
    2 * T.multiplicity (v 1) ≥ T.multiplicity (v 0) + T.multiplicity (v 2) ∧
    2 * T.multiplicity (v 2) ≥ T.multiplicity (v 1) + T.multiplicity (v 3) ∧
    2 * T.multiplicity (v 3) ≥ T.multiplicity (v 2) + T.multiplicity (v 4) ∧
    T.multiplicity (v 3) ≥ T.multiplicity (v 2))

end NumericalType
