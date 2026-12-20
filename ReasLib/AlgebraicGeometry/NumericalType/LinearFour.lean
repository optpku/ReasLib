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
# Weighted paths on four vertices

`NumericalType.IsLinearFourConfiguration` specifies four weight patterns
on an ordered path of four vertices. The weights can be constant, change
by a factor of two at the last vertex, or double after the second vertex.
In every pattern the restricted intersection matrix has diagonal entries
equal to minus twice the corresponding weights. Consecutive vertices
intersect with the larger of their weights, and nonconsecutive vertices
have zero intersection. The predicate also imposes the multiplicity
inequalities that make the product of this matrix with the restricted
multiplicity vector componentwise nonpositive.
-/

@[expose] public section

/-- The four possible weighted linear configurations obtained by restricting a
numerical type to four ordered indices. -/
public def NumericalType.IsLinearFourConfiguration (T : NumericalType)
    (v : Fin 4 ↪ Fin T.n) : Prop :=
  (T.weight ∘ v =
      ![T.weight (v 0), T.weight (v 0), T.weight (v 0), T.weight (v 0)] ∧
    T.intersection.submatrix v v =
      ![![-(2 * (T.weight (v 0) : ℤ)), T.weight (v 0), 0, 0],
        ![(T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
          T.weight (v 0), 0],
        ![0, (T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
          T.weight (v 0)],
        ![0, 0, (T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ))]] ∧
    2 * T.multiplicity (v 0) ≥ T.multiplicity (v 1) ∧
    2 * T.multiplicity (v 1) ≥
      T.multiplicity (v 0) + T.multiplicity (v 2) ∧
    2 * T.multiplicity (v 2) ≥
      T.multiplicity (v 1) + T.multiplicity (v 3) ∧
    2 * T.multiplicity (v 3) ≥ T.multiplicity (v 2)) ∨
  (T.weight ∘ v =
      ![T.weight (v 0), T.weight (v 0), T.weight (v 0),
        2 * T.weight (v 0)] ∧
    T.intersection.submatrix v v =
      ![![-(2 * (T.weight (v 0) : ℤ)), T.weight (v 0), 0, 0],
        ![(T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
          T.weight (v 0), 0],
        ![0, (T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
          2 * (T.weight (v 0) : ℤ)],
        ![0, 0, 2 * (T.weight (v 0) : ℤ),
          -(4 * (T.weight (v 0) : ℤ))]] ∧
    2 * T.multiplicity (v 0) ≥ T.multiplicity (v 1) ∧
    2 * T.multiplicity (v 1) ≥
      T.multiplicity (v 0) + T.multiplicity (v 2) ∧
    2 * T.multiplicity (v 2) ≥
      T.multiplicity (v 1) + 2 * T.multiplicity (v 3) ∧
    2 * T.multiplicity (v 3) ≥ T.multiplicity (v 2)) ∨
  (T.weight ∘ v =
      ![2 * T.weight (v 3), 2 * T.weight (v 3),
        2 * T.weight (v 3), T.weight (v 3)] ∧
    T.intersection.submatrix v v =
      ![![-(4 * (T.weight (v 3) : ℤ)), 2 * (T.weight (v 3) : ℤ), 0, 0],
        ![2 * (T.weight (v 3) : ℤ), -(4 * (T.weight (v 3) : ℤ)),
          2 * (T.weight (v 3) : ℤ), 0],
        ![0, 2 * (T.weight (v 3) : ℤ), -(4 * (T.weight (v 3) : ℤ)),
          2 * (T.weight (v 3) : ℤ)],
        ![0, 0, 2 * (T.weight (v 3) : ℤ),
          -(2 * (T.weight (v 3) : ℤ))]] ∧
    2 * T.multiplicity (v 0) ≥ T.multiplicity (v 1) ∧
    2 * T.multiplicity (v 1) ≥
      T.multiplicity (v 0) + T.multiplicity (v 2) ∧
    2 * T.multiplicity (v 2) ≥
      T.multiplicity (v 1) + T.multiplicity (v 3) ∧
    T.multiplicity (v 3) ≥ T.multiplicity (v 2)) ∨
  (T.weight ∘ v =
      ![T.weight (v 0), T.weight (v 0),
        2 * T.weight (v 0), 2 * T.weight (v 0)] ∧
    T.intersection.submatrix v v =
      ![![-(2 * (T.weight (v 0) : ℤ)), T.weight (v 0), 0, 0],
        ![(T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ)),
          2 * (T.weight (v 0) : ℤ), 0],
        ![0, 2 * (T.weight (v 0) : ℤ), -(4 * (T.weight (v 0) : ℤ)),
          2 * (T.weight (v 0) : ℤ)],
        ![0, 0, 2 * (T.weight (v 0) : ℤ),
          -(4 * (T.weight (v 0) : ℤ))]] ∧
    2 * T.multiplicity (v 0) ≥ T.multiplicity (v 1) ∧
    2 * T.multiplicity (v 1) ≥
      T.multiplicity (v 0) + 2 * T.multiplicity (v 2) ∧
    2 * T.multiplicity (v 2) ≥
      T.multiplicity (v 1) + T.multiplicity (v 3) ∧
    2 * T.multiplicity (v 3) ≥ T.multiplicity (v 2))

namespace NumericalType

end NumericalType
