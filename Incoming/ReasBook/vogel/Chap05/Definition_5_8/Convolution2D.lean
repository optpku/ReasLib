/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.LinearAlgebra.Matrix.Convolution

/-!
# Two-dimensional discrete convolution

An integer-indexed complex kernel acts on a finite rectangular array through a
block Toeplitz matrix with Toeplitz blocks. The convolution acts on the
column-stacked input and reshapes the result to the original dimensions.
-/

open scoped Matrix

/- vogel | Chap05.Definition_5_8 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Definition_5_8.Convolution2D
HTTB is the source term for the block Toeplitz matrix with Toeplitz blocks
given by `Matrix.bttb`.
-/
#check (_root_.Matrix.discreteConvolution2D :
  ∀ {n_x n_y : ℕ} (t : ℤ → ℤ → ℂ) (f : Matrix (Fin n_x) (Fin n_y) ℂ),
    Matrix (Fin n_x) (Fin n_y) ℂ)

/- The HTTB reconstruction reads vector coordinate `(j, i)` for array entry `(i, j)`. -/
#check (_root_.Matrix.discreteConvolution2D_def :
  ∀ {n_x n_y : ℕ} (t : ℤ → ℤ → ℂ) (f : Matrix (Fin n_x) (Fin n_y) ℂ),
    Matrix.discreteConvolution2D t f =
      Matrix.of fun i j ↦ (Matrix.bttb n_x n_y t *ᵥ f.vec) (j, i))

/- Column stacking the convolution output recovers the HTTB matrix-vector action. -/
#check (_root_.Matrix.vec_discreteConvolution2D :
  ∀ {n_x n_y : ℕ} (t : ℤ → ℤ → ℂ) (f : Matrix (Fin n_x) (Fin n_y) ℂ),
    (Matrix.discreteConvolution2D t f).vec = Matrix.bttb n_x n_y t *ᵥ f.vec)
