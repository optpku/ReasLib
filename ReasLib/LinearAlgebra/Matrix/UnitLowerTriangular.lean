/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Unit lower triangular matrices

A unit lower triangular matrix has zeros above the diagonal and ones on the
diagonal. The lower triangular condition is expressed by block triangularity
for the dual order on the indices. With a finite linearly ordered index type
and coefficients in a commutative ring, the determinant of such a matrix is one.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 1.
-/

@[expose] public section

namespace Matrix

variable {n R : Type*} [Preorder n] [Zero R] [One R]

/-- A square matrix is unit lower triangular when it is lower triangular and all of its diagonal
entries are `1`. The lower-triangular part reuses the canonical `BlockTriangular toDual` owner. -/
def IsUnitLowerTriangular (M : Matrix n n R) : Prop :=
  M.BlockTriangular OrderDual.toDual ∧ M.diag = 1

/-- A unit lower triangular matrix is block triangular for the order-dual index map. -/
theorem IsUnitLowerTriangular.blockTriangular_toDual {M : Matrix n n R}
    (hM : M.IsUnitLowerTriangular) :
    M.BlockTriangular OrderDual.toDual :=
  hM.1

/-- The diagonal of a unit lower triangular matrix is the constant function with value `1`. -/
theorem IsUnitLowerTriangular.diag_eq_one {M : Matrix n n R}
    (hM : M.IsUnitLowerTriangular) :
    M.diag = 1 :=
  hM.2

/-- An entry of a unit lower triangular matrix vanishes when its row index is strictly less
than its column index. -/
theorem IsUnitLowerTriangular.apply_eq_zero {M : Matrix n n R}
    (hM : M.IsUnitLowerTriangular) {i j : n} (hij : i < j) :
    M i j = 0 :=
  hM.blockTriangular_toDual <| by
    simpa using (OrderDual.toDual_lt_toDual.mpr hij)

/-- Every diagonal entry of a unit lower triangular matrix is `1`. -/
theorem IsUnitLowerTriangular.apply_diag {M : Matrix n n R}
    (hM : M.IsUnitLowerTriangular) (i : n) :
    M i i = 1 := by
  simpa using congrFun hM.diag_eq_one i

/-- A unit lower triangular matrix over a commutative ring has determinant `1`. -/
theorem IsUnitLowerTriangular.det_eq_one {ι S : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing S] {M : Matrix ι ι S} (hM : M.IsUnitLowerTriangular) : M.det = 1 := by
  rw [Matrix.det_of_lowerTriangular M hM.blockTriangular_toDual]
  simp [hM.apply_diag]

end Matrix
