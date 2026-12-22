/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.ElementaryOperations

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

variable {m : ℕ}

/-- Swapping two distinct columns of a matrix is right multiplication by the
corresponding elementary column-swap matrix. -/
theorem swappedColumns_eq_mul_columnSwapMatrix
    (A : Matrix (Fin m) (Fin n) R)
    (i j : Fin n)
    (hij : i ≠ j) :
    A.submatrix id (Equiv.swap i j) = A * Matrix.swap R i j := by
  by_cases hEq : i = j
  · exact (hij hEq).elim
  · ext r k
    simpa only [Matrix.submatrix_apply, Matrix.mul_apply_eq_vecMul, id_eq,
      Function.comp_apply] using
      congrFun (Matrix.vecMul_swap i j (A r)).symm k

/-- Negating one column of a matrix is right multiplication by the
corresponding elementary column-sign matrix. -/
theorem negatedColumn_eq_mul_columnNegMatrix
    (A : Matrix (Fin m) (Fin n) R)
    (i : Fin n) :
    A.updateCol i (-A.col i) = A * Matrix.signChange i := by
  ext r k
  by_cases hki : k = i
  · subst k
    simp [Matrix.signChange, Matrix.mul_apply]
  · simp [Matrix.signChange, Matrix.mul_apply, hki]

/-- Adding a scalar multiple of one distinct column to another is right
multiplication by the corresponding elementary column-addition matrix. -/
theorem columnAdd_eq_mul_columnAddMatrix
    (A : Matrix (Fin m) (Fin n) R)
    (source target : Fin n)
    (c : R)
    (h : source ≠ target) :
    A.updateCol target (A.col target + c • A.col source) =
      A * Matrix.transvection source target c := by
  by_cases hEq : source = target
  · exact (h hEq).elim
  · unfold Matrix.transvection
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_single_eq_updateCol_zero]
    ext r k
    by_cases hkt : k = target
    · subst k
      simp
    · simp [hkt]

end Matrix
