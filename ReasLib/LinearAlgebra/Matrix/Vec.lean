/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Vectorizing rectangular matrices

Column-stacked vectorization indexes each matrix entry by its column followed by
its row. Reconstructing the matrix by swapping these indices is inverse to
vectorization in both directions.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 5.
-/

public section

open scoped Matrix

universe u

namespace Matrix

variable {α : Type u}

/-- Reconstructing a matrix from its vectorization is the canonical `Matrix.of`
constructor applied to the swapped product indices. -/
theorem of_vec {n_x n_y : ℕ} (c : Matrix (Fin n_x) (Fin n_y) α) :
    Matrix.of (fun i j ↦ c.vec (j, i)) = c := by
  ext i j
  rfl

/-- Vectorizing the canonical reconstruction from a column-stacked array
indexed by `Fin n_y × Fin n_x` recovers that array. -/
theorem vec_of_swap {n_x n_y : ℕ} (v : Fin n_y × Fin n_x → α) :
    Matrix.vec (Matrix.of fun i j ↦ v (j, i)) = v := by
  funext ij
  cases ij
  rfl

/-- Column-stacking the Hadamard product of two finite matrices gives diagonal
multiplication by the column-stacked left factor. -/
theorem vec_hadamard_eq_diagonal_mulVec {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [NonUnitalNonAssocSemiring α]
    (A B : Matrix m n α) :
    Matrix.vec (Matrix.hadamard A B) = Matrix.diagonal (Matrix.vec A) *ᵥ Matrix.vec B := by
  rw [Matrix.vec_hadamard]
  funext i
  exact (Matrix.mulVec_diagonal (Matrix.vec A) (Matrix.vec B) i).symm

end Matrix
