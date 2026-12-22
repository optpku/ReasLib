/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

module

public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Coordinate projections

A coordinate projection is idempotent and selects a diagonal entry by the
trace pairing. Weighted sums give arbitrary diagonal matrices. These facts
apply to both diagonal constraints in semidefinite programming and the
coordinate scalings of a linear flow.
-/

@[expose] public section

namespace Matrix

variable {ι : Type*} [DecidableEq ι]

/-- The coordinate projection onto the `i`-th coordinate. -/
def coordinateProj (R : Type*) [Zero R] [One R] (i : ι) : Matrix ι ι R :=
  diagonal (Pi.single i 1)

variable {R : Type*} [Semiring R] [Fintype ι]

/-- Each coordinate projection is idempotent. -/
theorem coordinateProj_mul_self (i : ι) :
    coordinateProj R i * coordinateProj R i = coordinateProj R i := by
  rw [coordinateProj, diagonal_single, single_mul_single_same, one_mul]

/-- Projecting a diagonal matrix retains one of its diagonal entries. -/
theorem coordinateProj_mul_diagonal (i : ι) (d : ι → R) :
    coordinateProj R i * diagonal d = diagonal (Pi.single i (d i)) := by
  rw [coordinateProj, diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases hk : k = i <;> simp [hk]

/-- Pairing a coordinate projection with a matrix by trace extracts a diagonal entry. -/
theorem trace_coordinateProj_mul (X : Matrix ι ι R) (i : ι) :
    trace (coordinateProj R i * X) = X i i := by
  simp only [coordinateProj, diagonal_single, trace_single_mul, one_smul]

/-- Expand a diagonal matrix in the coordinate projections. -/
theorem sum_smul_coordinateProj (y : ι → R) :
    (∑ i, y i • coordinateProj R i) = diagonal y := by
  simpa only [coordinateProj, diagonal_single, smul_single, smul_eq_mul, mul_one] using
    sum_single_eq_diagonal y

end Matrix
