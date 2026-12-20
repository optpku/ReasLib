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
# Weighted paths on two vertices

`NumericalType.IsLinearTwoConfiguration` specifies three configurations for
an ordered pair of distinct indices. The second weight is one, two, or
three times the first. The intersection between the vertices equals the
second weight, and each self-intersection is minus twice the corresponding
weight. The multiplicity inequalities in each case bound the ratio of the
first multiplicity to the second.
-/

@[expose] public section

/-- The three possible weighted linear configurations obtained by restricting a
numerical type to two ordered indices. -/
public def NumericalType.IsLinearTwoConfiguration (T : NumericalType)
    (v : Fin 2 ↪ Fin T.n) : Prop :=
  (T.weight ∘ v = ![T.weight (v 0), T.weight (v 0)] ∧
      T.intersection.submatrix v v =
        ![![-(2 * (T.weight (v 0) : ℤ)), T.weight (v 0)],
          ![(T.weight (v 0) : ℤ), -(2 * (T.weight (v 0) : ℤ))]] ∧
      2 * T.multiplicity (v 0) ≥ T.multiplicity (v 1) ∧
      2 * T.multiplicity (v 1) ≥ T.multiplicity (v 0)) ∨
    (T.weight ∘ v = ![T.weight (v 0), 2 * T.weight (v 0)] ∧
      T.intersection.submatrix v v =
        ![![-(2 * (T.weight (v 0) : ℤ)), 2 * (T.weight (v 0) : ℤ)],
          ![2 * (T.weight (v 0) : ℤ), -(4 * (T.weight (v 0) : ℤ))]] ∧
      T.multiplicity (v 0) ≥ T.multiplicity (v 1) ∧
      2 * T.multiplicity (v 1) ≥ T.multiplicity (v 0)) ∨
    (T.weight ∘ v = ![T.weight (v 0), 3 * T.weight (v 0)] ∧
      T.intersection.submatrix v v =
        ![![-(2 * (T.weight (v 0) : ℤ)), 3 * (T.weight (v 0) : ℤ)],
          ![3 * (T.weight (v 0) : ℤ), -(6 * (T.weight (v 0) : ℤ))]] ∧
      2 * T.multiplicity (v 0) ≥ 3 * T.multiplicity (v 1) ∧
      2 * T.multiplicity (v 1) ≥ T.multiplicity (v 0))

