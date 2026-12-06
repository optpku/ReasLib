/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Fourier.NormalizedMatrix

/-!
# Normalized Fourier matrix

The cyclic Fourier root, its diagonal spectrum, and the normalized Fourier matrix and
its unitarity are given by the corresponding constructions and laws below.
-/

public section

noncomputable section

/- vogel | Chap05.Definition_5_1_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Definition_5_1_1.FourierMatrix -/
#check (_root_.Matrix.normalizedFourier :
  ∀ (n : ℕ) [NeZero n], Matrix (Fin n) (Fin n) ℂ)

#check (_root_.Matrix.cyclicFourierRoot :
  ∀ (n : ℕ) [NeZero n], ℂ)

#check (_root_.Matrix.cyclicFourierRoot_eq_stdAddChar :
  ∀ (n : ℕ) [NeZero n], Matrix.cyclicFourierRoot n = ZMod.stdAddChar (-1 : ZMod n))

#check (_root_.Matrix.cyclicFourierRoot_eq_exp :
  ∀ (n : ℕ) [NeZero n], Matrix.cyclicFourierRoot n = Complex.exp (-Complex.I * 2 * Real.pi / n))

#check (_root_.Matrix.cyclicFourierSpectrum :
  ∀ (n : ℕ) [NeZero n], Fin n → ℂ)

#check (_root_.Matrix.cyclicFourierSpectrum_apply :
  ∀ (n : ℕ) [NeZero n] (k : Fin n),
    Matrix.cyclicFourierSpectrum n k = Matrix.cyclicFourierRoot n ^ (k : ℕ))

#check (_root_.Matrix.normalizedFourier_apply :
  ∀ (n : ℕ) [NeZero n] (i j : Fin n),
    Matrix.normalizedFourier n i j =
      Matrix.cyclicFourierRoot n ^ ((i : ℕ) * (j : ℕ)) / Real.sqrt n)

#check (_root_.Matrix.normalizedFourier_mem_unitaryGroup :
  ∀ (n : ℕ) [NeZero n], Matrix.normalizedFourier n ∈ Matrix.unitaryGroup (Fin n) ℂ)

#check (_root_.Matrix.normalizedFourierUnitary :
  ∀ (n : ℕ) [NeZero n], Matrix.unitaryGroup (Fin n) ℂ)

namespace Matrix

/-- The primitive cyclic Fourier root for the normalized Fourier matrix on `Fin n`. -/
@[expose] def fourierRoot (n : ℕ) [NeZero n] : ℂ :=
  Matrix.cyclicFourierRoot n

/-- `Matrix.fourierRoot` is the standard additive character on `ZMod n` evaluated at `-1`. -/
theorem fourierRoot_eq_stdAddChar (n : ℕ) [NeZero n] :
    Matrix.fourierRoot n = ZMod.stdAddChar (-1 : ZMod n) :=
  Matrix.cyclicFourierRoot_eq_stdAddChar n

/-- The diagonal spectrum `k ↦ w^k` associated with `Matrix.fourierRoot`. -/
@[expose] def fourierSpectrum (n : ℕ) [NeZero n] : Fin n → ℂ :=
  Matrix.cyclicFourierSpectrum n

/-- The normalized Fourier matrix on `Fin n` with entries `w^(i * j) / √n`. -/
@[expose] def fourierMatrix (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.normalizedFourier n

/-- The exponential formula `w = exp (-Complex.I * 2 * Real.pi / n)` for `Matrix.fourierRoot`. -/
theorem fourierRoot_eq_exp (n : ℕ) [NeZero n] :
    Matrix.fourierRoot n = Complex.exp (-Complex.I * 2 * Real.pi / n) :=
  Matrix.cyclicFourierRoot_eq_exp n

/-- The diagonal spectrum of the Fourier diagonalization is `k ↦ w^k`. -/
theorem fourierSpectrum_apply (n : ℕ) [NeZero n] (k : Fin n) :
    Matrix.fourierSpectrum n k = Matrix.fourierRoot n ^ (k : ℕ) :=
  Matrix.cyclicFourierSpectrum_apply n k

/-- The entrywise formula for `Matrix.fourierMatrix`. -/
theorem fourierMatrix_apply (n : ℕ) [NeZero n] (i j : Fin n) :
    Matrix.fourierMatrix n i j =
      Matrix.fourierRoot n ^ ((i : ℕ) * (j : ℕ)) / Real.sqrt n :=
  Matrix.normalizedFourier_apply n i j

/-- The normalized Fourier matrix belongs to `Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem fourierMatrix_mem_unitaryGroup (n : ℕ) [NeZero n] :
    Matrix.fourierMatrix n ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  Matrix.normalizedFourier_mem_unitaryGroup n

end Matrix
