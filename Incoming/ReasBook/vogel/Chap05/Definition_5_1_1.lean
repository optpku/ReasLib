/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Fourier.NormalizedMatrix
public import ReasLib.Analysis.Fourier.Transform

/-!
# Normalized discrete Fourier transforms

The normalized Fourier matrix and its conjugate transpose act on complex vectors.
The coordinate formulas give the negative-phase forward sum and the scaled positive-phase
inverse sum.
-/

public section

open scoped Matrix BigOperators

noncomputable section

/- vogel | Chap05.Definition_5_1_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Definition_5_1_1
The normalized discrete Fourier transform on `Fin n → ℂ` is induced by the normalized Fourier
matrix. -/
#check (_root_.Matrix.normalizedDFT :
  ∀ (n : ℕ) [NeZero n], (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))

#check (_root_.Matrix.normalizedDFT_apply :
  ∀ (n : ℕ) [NeZero n] (f : Fin n → ℂ) (i : Fin n),
    Matrix.normalizedDFT n f i = ∑ j : Fin n, Matrix.normalizedFourier n i j * f j)

/- Definition 5.1 (2): the Chapter 5 normalized Fourier matrix is `Matrix.normalizedFourier`.
Its entrywise and exponential root formulas are `Matrix.normalizedFourier_apply` and
`Matrix.cyclicFourierRoot_eq_exp`, respectively. -/
#check (_root_.Matrix.normalizedFourier :
  ∀ (n : ℕ) [NeZero n], Matrix (Fin n) (Fin n) ℂ)

#check (_root_.Matrix.normalizedFourier_apply :
  ∀ (n : ℕ) [NeZero n] (i j : Fin n),
    Matrix.normalizedFourier n i j =
      Matrix.cyclicFourierRoot n ^ ((i : ℕ) * (j : ℕ)) / Real.sqrt n)

#check (_root_.Matrix.cyclicFourierRoot_eq_exp :
  ∀ (n : ℕ) [NeZero n], Matrix.cyclicFourierRoot n = Complex.exp (-Complex.I * 2 * Real.pi / n))

#check (_root_.Matrix.normalizedDFT_apply_exp :
  ∀ (n : ℕ) [NeZero n] (f : Fin n → ℂ) (i : Fin n),
    Matrix.normalizedDFT n f i =
      ∑ j : Fin n,
        (Complex.exp (-Complex.I * 2 * Real.pi / n)) ^ ((i : ℕ) * (j : ℕ)) / Real.sqrt n * f j)

#check (_root_.Matrix.normalizedInvDFT :
  ∀ (n : ℕ) [NeZero n], (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))

#check (_root_.Matrix.normalizedInvDFT_apply :
  ∀ (n : ℕ) [NeZero n] (g : Fin n → ℂ) (i : Fin n),
    Matrix.normalizedInvDFT n g i = ∑ j : Fin n, ((Matrix.normalizedFourier n)ᴴ) i j * g j)

/- The positive-phase exponential sum with coefficient `1 / n` gives each normalized inverse
coordinate after additional scaling by `1 / √n`. -/
#check (_root_.Matrix.normalizedInvDFT_apply_exp :
  ∀ (n : ℕ) [NeZero n] (g : Fin n → ℂ) (i : Fin n),
    ((Real.sqrt n : ℂ)⁻¹) * Matrix.normalizedInvDFT n g i =
      (n : ℂ)⁻¹ *
        ∑ j : Fin n, g j *
          Complex.exp (Complex.I * 2 * Real.pi * (((i : ℕ) * (j : ℕ) : ℂ) / n)))

/- Definition 5.1 (4): the conjugate transpose of the Fourier matrix times the Fourier matrix
is the identity. -/
#check (_root_.Matrix.normalizedFourier_conjTranspose_mul :
  ∀ (n : ℕ) [NeZero n], (Matrix.normalizedFourier n)ᴴ * Matrix.normalizedFourier n = 1)
