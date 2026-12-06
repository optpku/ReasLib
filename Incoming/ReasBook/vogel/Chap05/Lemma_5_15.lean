/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Fourier.Circulant

/-!
# Fourier diagonalization of the circulant right shift

The right shift is a specialization of general circulant Fourier diagonalization.
Its first column generates the shift, and its normalized DFT is the scaled cyclic spectrum.
-/

open scoped Matrix

/-
vogel | Chap05.Lemma_5_15 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Lemma_5_15
The original circulant right shift is the right-shift specialization of the general
circulant diagonalization in Proposition 5.6. Its diagonal entries in the normalized
Fourier basis are the cyclic Fourier spectrum.
-/
#check (_root_.Matrix.cyclicRightShift_eq_fourierDiagonal :
  ∀ (n : ℕ) [NeZero n],
    Matrix.cyclicRightShift n =
      (Matrix.normalizedFourier n)ᴴ * Matrix.diagonal (Matrix.cyclicFourierSpectrum n) *
        Matrix.normalizedFourier n)

section

variable (n : ℕ) [NeZero n]

#check (_root_.Matrix.circulantRightShift_eq_cyclicRightShift (α := ℂ) n :
  Matrix.circulantRightShift (α := ℂ) n = Matrix.cyclicRightShift (α := ℂ) n)

/- The shift is recovered by forming the circulant of its first column. -/
#check (_root_.Matrix.circulant_col_zero_reconstruct
    (fun i : Fin n ↦ if i.1 = 1 % n then (1 : ℂ) else 0) :
  Matrix.circulant ((Matrix.circulantRightShift (α := ℂ) n).col 0) =
    Matrix.circulantRightShift (α := ℂ) n)

/- The first column of the shift is the standard basis vector at `1 : Fin n`. -/
#check (_root_.Matrix.circulantRightShift_col_zero (α := ℂ) n :
  (Matrix.circulantRightShift (α := ℂ) n).col 0 = Pi.single (1 : Fin n) (1 : ℂ))

end

/- Column `1` of the normalized Fourier matrix is the cyclic spectrum scaled by `1 / √n`. -/
#check (_root_.Matrix.normalizedFourier_col_one :
  ∀ (n : ℕ) [NeZero n],
    (Matrix.normalizedFourier n).col (1 : Fin n) = (1 / Real.sqrt n : ℂ) • Matrix.cyclicFourierSpectrum n)

/-
The first column of the shift is its generator at the residue `1 % n`. Its normalized DFT
is column `1` of the normalized Fourier matrix, namely the cyclic spectrum scaled by `1 / √n`.
-/
#check (_root_.Matrix.normalizedDFT_circulantRightShift_col_zero :
  ∀ (n : ℕ) [NeZero n],
    Matrix.normalizedDFT n ((Matrix.circulantRightShift n).col 0) =
      (1 / Real.sqrt n : ℂ) • Matrix.cyclicFourierSpectrum n)
