/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import ReasLib.AlgebraicGeometry.NumericalType
public import ReasLib.AlgebraicGeometry.NumericalType.MinusTwoIndex

/-!
# Linear configurations on three indices

`NumericalType.IsLinearThreeConfiguration` describes three weighted chains on
three selected components. The endpoints have zero intersection with each other
and each diagonal entry is minus twice the corresponding weight. The three
cases give the weights, adjacent intersections and multiplicity inequalities
for a uniform chain and for a chain whose last component has double or half
the weight of the first two.
-/

@[expose] public section

namespace NumericalType

/-- The three possible weighted linear configurations obtained by restricting a
numerical type to three ordered indices. -/
public def IsLinearThreeConfiguration (T : NumericalType)
    (v : Fin 3 ↪ Fin T.n) : Prop :=
  (T.weight ∘ v =
      ![T.weight (v 0), T.weight (v 0), T.weight (v 0)] ∧
    T.intersection.submatrix v v =
      ![![-(2 * (T.weight (v 0) : ℤ)), T.weight (v 0), 0],
        ![(T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)), T.weight (v 0)],
        ![0, (T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ))]] ∧
    2 * T.multiplicity (v 0) ≥ T.multiplicity (v 1) ∧
    2 * T.multiplicity (v 1) ≥
      T.multiplicity (v 0) + T.multiplicity (v 2) ∧
    2 * T.multiplicity (v 2) ≥ T.multiplicity (v 1)) ∨
  (T.weight ∘ v =
      ![T.weight (v 0), T.weight (v 0), 2 * T.weight (v 0)] ∧
    T.intersection.submatrix v v =
      ![![-(2 * (T.weight (v 0) : ℤ)), T.weight (v 0), 0],
        ![(T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
          2 * (T.weight (v 0) : ℤ)],
        ![0, 2 * (T.weight (v 0) : ℤ), -(4 * (T.weight (v 0) : ℤ))]] ∧
    2 * T.multiplicity (v 0) ≥ T.multiplicity (v 1) ∧
    2 * T.multiplicity (v 1) ≥
      T.multiplicity (v 0) + 2 * T.multiplicity (v 2) ∧
    2 * T.multiplicity (v 2) ≥ T.multiplicity (v 1)) ∨
  (T.weight ∘ v =
      ![2 * T.weight (v 2), 2 * T.weight (v 2), T.weight (v 2)] ∧
    T.intersection.submatrix v v =
      ![![-(4 * (T.weight (v 2) : ℤ)), 2 * (T.weight (v 2) : ℤ), 0],
        ![2 * (T.weight (v 2) : ℤ), -(4 * (T.weight (v 2) : ℤ)),
          2 * (T.weight (v 2) : ℤ)],
        ![0, 2 * (T.weight (v 2) : ℤ), -(2 * (T.weight (v 2) : ℤ))]] ∧
    2 * T.multiplicity (v 0) ≥ T.multiplicity (v 1) ∧
    2 * T.multiplicity (v 1) ≥
      T.multiplicity (v 0) + T.multiplicity (v 2) ∧
    T.multiplicity (v 2) ≥ T.multiplicity (v 1))

end NumericalType
