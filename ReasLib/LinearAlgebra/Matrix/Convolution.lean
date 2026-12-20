/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import ReasLib.LinearAlgebra.Matrix.Toeplitz
public import ReasLib.LinearAlgebra.Matrix.Vec

/-!
# Discrete convolution by Toeplitz matrices

A centered complex kernel on the integers acts on a finite vector by a Toeplitz
matrix. The entry formula sums the input values weighted by the kernel at the
signed differences of the indices.

For a two-dimensional kernel, the analogous operator is a block Toeplitz matrix
with Toeplitz blocks. The module gives the entrywise double sum and identifies the
column-stacked output with the matrix-vector product on the column-stacked input.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 5.
-/

public section

open scoped BigOperators Matrix

namespace Matrix

/-- The discrete convolution of a centered complex kernel `t : ℤ → ℂ` with a finite
complex vector `f : Fin n → ℂ`, given by the Toeplitz matrix of `t` acting on `f`. -/
@[expose]
def discreteConvolution {n : ℕ} (t : ℤ → ℂ) (f : Fin n → ℂ) : Fin n → ℂ :=
  toeplitzByDiag n t *ᵥ f

/-- Discrete convolution with `t` equals the product of its Toeplitz matrix with
the vector `f`. -/
theorem discreteConvolution_def {n : ℕ} (t : ℤ → ℂ) (f : Fin n → ℂ) :
    discreteConvolution t f = toeplitzByDiag n t *ᵥ f := rfl

/-- At index `i`, discrete convolution sums `t (i - j) * f j` over the vector indices
`j`, with the difference taken in `ℤ`. -/
theorem discreteConvolution_apply {n : ℕ} (t : ℤ → ℂ) (f : Fin n → ℂ) (i : Fin n) :
    discreteConvolution t f i = ∑ j : Fin n, t (((i : ℕ) : ℤ) - (j : ℕ)) * f j := by
  simpa [discreteConvolution, toeplitzByDiag_apply] using
    mulVec_apply_eq_sum (toeplitzByDiag n t) f i

/-- The two-dimensional discrete convolution of an integer-indexed complex kernel `t`
with a finite complex array `f`, given by the block Toeplitz matrix with Toeplitz blocks
acting on the column-stacked array and reshaped to the original dimensions. -/
@[expose]
def discreteConvolution2D {n_x n_y : ℕ} (t : ℤ → ℤ → ℂ)
    (f : Matrix (Fin n_x) (Fin n_y) ℂ) : Matrix (Fin n_x) (Fin n_y) ℂ :=
  Matrix.of fun i j ↦ (Matrix.bttb n_x n_y t *ᵥ f.vec) (j, i)

/-- Two-dimensional discrete convolution reconstructs the array from the action of the
block Toeplitz matrix with Toeplitz blocks, reading the vector at `(j, i)` for entry `(i, j)`. -/
theorem discreteConvolution2D_def {n_x n_y : ℕ} (t : ℤ → ℤ → ℂ)
    (f : Matrix (Fin n_x) (Fin n_y) ℂ) :
    Matrix.discreteConvolution2D t f =
      Matrix.of fun i j ↦ (Matrix.bttb n_x n_y t *ᵥ f.vec) (j, i) := by
  rfl

/-- At entry `(i, j)`, two-dimensional discrete convolution with kernel `t` sums
over all input entries `f i' j'`, each multiplied on the left by `t` evaluated
at the signed integer differences `i - i'` and `j - j'`. -/
theorem discreteConvolution2D_apply {n_x n_y : ℕ} (t : ℤ → ℤ → ℂ)
    (f : Matrix (Fin n_x) (Fin n_y) ℂ) (i : Fin n_x) (j : Fin n_y) :
    Matrix.discreteConvolution2D t f i j =
      ∑ i' : Fin n_x, ∑ j' : Fin n_y,
        t (((i : ℕ) : ℤ) - (i' : ℕ)) (((j : ℕ) : ℤ) - (j' : ℕ)) * f i' j' := by
  rw [Matrix.discreteConvolution2D_def, Matrix.of_apply, Matrix.mulVec_apply_eq_sum,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.bttb_apply, Matrix.vec]

/-- Vectorizing the two-dimensional discrete convolution gives the product of the block
Toeplitz matrix with Toeplitz blocks and the vectorized input array. -/
theorem vec_discreteConvolution2D {n_x n_y : ℕ} (t : ℤ → ℤ → ℂ)
    (f : Matrix (Fin n_x) (Fin n_y) ℂ) :
    (Matrix.discreteConvolution2D t f).vec = Matrix.bttb n_x n_y t *ᵥ f.vec := by
  rw [Matrix.discreteConvolution2D_def, Matrix.vec_of_swap]

end Matrix
