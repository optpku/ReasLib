/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Fourier.NormalizedMatrix

/-!
# Fourier-diagonal projection

The projection conjugates a matrix into the normalized Fourier basis, discards
off-diagonal entries, and conjugates back.
-/

open scoped Matrix

/- vogel | Chap05.Lemma_5_21 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Lemma_5_21.Projection -/
#check (_root_.Matrix.fourierDiagonalProjection :
  ∀ {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ), Matrix (Fin n) (Fin n) ℂ)

#check (_root_.Matrix.fourierDiagonalProjection_def :
  ∀ {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ),
    Matrix.fourierDiagonalProjection A =
      (Matrix.normalizedFourier n)ᴴ *
        Matrix.diagonal ((Matrix.normalizedFourier n * A * (Matrix.normalizedFourier n)ᴴ).diag) *
        Matrix.normalizedFourier n)
