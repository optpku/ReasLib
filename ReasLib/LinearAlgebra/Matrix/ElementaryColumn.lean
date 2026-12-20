/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Matrix.Swap
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Elementary column matrices

Over a commutative ring, swapping two columns, negating a column, and adding
a multiple of one column to a distinct column are realized by right
multiplication by elementary matrices. The swap and sign changes are
self-inverse, and the addition is a transvection. The determinants of
these elementary matrices are units.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer
  Programming*, Section 1.5.
-/

open scoped Matrix

public section

namespace Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The elementary column-swap matrix exchanging columns `i` and `j`. -/
abbrev columnSwapMatrix (i j : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.swap R i j

/-- The elementary column-sign matrix negating column `i`. -/
@[expose]
def columnNegMatrix (i : Fin n) : Matrix (Fin n) (Fin n) R :=
  fun r c ↦ if r = c then if r = i then (-1 : R) else 1 else 0

/-- The elementary column-addition matrix adding `c` times column `source` to column `target`. -/
abbrev columnAddMatrix (source target : Fin n) (c : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.transvection source target c

/-- A square matrix is elementary unimodular if it is a column swap with distinct indices,
a column sign change, or a distinct-index column addition. -/
@[expose]
def IsElementaryUnimodularColumnMatrix (M : Matrix (Fin n) (Fin n) R) : Prop :=
  (∃ i j : Fin n, i ≠ j ∧ M = columnSwapMatrix i j) ∨
    (∃ i : Fin n, M = columnNegMatrix i) ∨
      ∃ source target : Fin n, ∃ c : R, source ≠ target ∧ M = columnAddMatrix source target c

/-- The column-sign matrix is diagonal with entry `-1` at `i` and `1` elsewhere. -/
lemma columnNegMatrix_eq_diagonal (i : Fin n) :
    columnNegMatrix i = diagonal (fun j => if j = i then (-1 : R) else 1) := by
  ext r c
  rfl

/-- The column-sign matrix is its own multiplicative inverse. -/
lemma columnNegMatrix_mul_self (i : Fin n) :
    columnNegMatrix i * columnNegMatrix i = (1 : Matrix (Fin n) (Fin n) R) := by
  rw [columnNegMatrix_eq_diagonal, diagonal_mul_diagonal]
  ext r c
  by_cases hrc : r = c
  · subst c
    by_cases hri : r = i <;> simp [hri]
  · simp [hrc]

variable {m : ℕ}

/-- Swapping two distinct columns of a matrix is right multiplication by the
corresponding elementary column-swap matrix. -/
theorem swappedColumns_eq_mul_columnSwapMatrix
    (A : Matrix (Fin m) (Fin n) R)
    (i j : Fin n)
    (hij : i ≠ j) :
    A.submatrix id (Equiv.swap i j) = A * Matrix.columnSwapMatrix i j := by
  by_cases hEq : i = j
  · exact (hij hEq).elim
  · ext r k
    simpa only [Matrix.submatrix_apply, Matrix.mul_apply_eq_vecMul, id_eq,
      Matrix.columnSwapMatrix, Function.comp_apply] using
      congrFun (Matrix.vecMul_swap i j (A r)).symm k

/-- Negating one column of a matrix is right multiplication by the
corresponding elementary column-sign matrix. -/
theorem negatedColumn_eq_mul_columnNegMatrix
    (A : Matrix (Fin m) (Fin n) R)
    (i : Fin n) :
    A.updateCol i (-A.col i) = A * Matrix.columnNegMatrix i := by
  ext r k
  by_cases hki : k = i
  · subst k
    simp [Matrix.columnNegMatrix, Matrix.mul_apply]
  · simp [Matrix.columnNegMatrix, Matrix.mul_apply, hki]

/-- Adding a scalar multiple of one distinct column to another is right
multiplication by the corresponding elementary column-addition matrix. -/
theorem columnAdd_eq_mul_columnAddMatrix
    (A : Matrix (Fin m) (Fin n) R)
    (source target : Fin n)
    (c : R)
    (h : source ≠ target) :
    A.updateCol target (A.col target + c • A.col source) =
      A * Matrix.columnAddMatrix source target c := by
  by_cases hEq : source = target
  · exact (h hEq).elim
  · unfold Matrix.columnAddMatrix Matrix.transvection
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_single_eq_updateCol_zero]
    ext r k
    by_cases hkt : k = target
    · subst k
      simp
    · simp [hkt]

/-- The determinant of a column-swap matrix is a unit. -/
theorem isUnit_det_columnSwapMatrix (i j : Fin n) :
    IsUnit (columnSwapMatrix (R := R) i j).det := by
  have hmatrix : columnSwapMatrix (R := R) i j * columnSwapMatrix (R := R) i j = (1 : Matrix (Fin n) (Fin n) R) :=
    swap_mul_self i j
  have hdet : (columnSwapMatrix (R := R) i j).det * (columnSwapMatrix (R := R) i j).det = 1 := by
    simpa only [det_mul, det_one] using congrArg det hmatrix
  exact IsUnit.of_mul_eq_one _ hdet

/-- The determinant of a column-sign matrix is a unit. -/
theorem isUnit_det_columnNegMatrix (i : Fin n) :
    IsUnit (columnNegMatrix (R := R) i).det := by
  have hdet : (columnNegMatrix (R := R) i).det * (columnNegMatrix (R := R) i).det = 1 := by
    simpa only [det_mul, det_one] using congrArg det (columnNegMatrix_mul_self (R := R) i)
  exact IsUnit.of_mul_eq_one _ hdet

/-- The determinant of a distinct-index column-addition matrix is a unit. -/
theorem isUnit_det_columnAddMatrix (source target : Fin n) (c : R) (h : source ≠ target) :
    IsUnit (columnAddMatrix source target c).det := by
  have hdet : (columnAddMatrix source target c).det = 1 :=
    det_transvection_of_ne source target h c
  rw [hdet]
  exact isUnit_one

end Matrix
