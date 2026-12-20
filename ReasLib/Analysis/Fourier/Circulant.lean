/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Fourier.Matrix
public import ReasLib.Data.Fin.ZeroPad
public import ReasLib.LinearAlgebra.Matrix.Circulant
public import ReasLib.LinearAlgebra.Matrix.Convolution
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Group.Pi.Units

/-!
# Fourier diagonalization of circulant matrices

The normalized Fourier matrix diagonalizes the cyclic right shift and all complex
circulant matrices. The eigenvalues of a circulant matrix are the unnormalized
DFT of its generating column, and the columns of the conjugate transpose of the
normalized Fourier matrix are corresponding eigenvectors. Invertibility is
equivalent to every Fourier coefficient of the generating column being nonzero.

Cyclic convolution becomes pointwise multiplication under the DFT. The same
formulas compute Toeplitz matrix-vector products by embedding into a circulant
matrix of twice the size, padding the input with zeros, and taking the leading entries.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 5.
-/

public section

open scoped Matrix BigOperators Kronecker

noncomputable section

namespace Matrix

/-- The normalized discrete Fourier transform of the circulant right shift's first column,
whose generator is supported at `1 % n`, is the cyclic Fourier spectrum scaled by `1 / √n`. -/
theorem normalizedDFT_circulantRightShift_col_zero (n : ℕ) [NeZero n] :
    normalizedDFT n ((circulantRightShift n).col 0) =
      (1 / Real.sqrt n : ℂ) • cyclicFourierSpectrum n := by
  rw [normalizedDFT, mulVecLin_apply, circulantRightShift_col_zero, mulVec_single_one,
    normalizedFourier_col_one]

/-- The normalized Fourier matrix diagonalizes the cyclic right shift, with eigenvalues
given by the cyclic Fourier spectrum. -/
lemma cyclicRightShift_eq_fourierDiagonal
    (n : ℕ) [NeZero n] :
    cyclicRightShift n =
      (normalizedFourier n)ᴴ *
        diagonal (cyclicFourierSpectrum n) *
        normalizedFourier n := by
  change cyclicRightShift n = (normalizedFourier n)ᴴ *
    diagonal (fun i : Fin n ↦ cyclicFourierRoot n ^ (i : ℕ)) * normalizedFourier n
  -- Conjugating the right shift by the Fourier matrix reduces it to pointwise multiplication by
  -- the Fourier spectrum.
  have hmul :
      normalizedFourier n * cyclicRightShift n =
        diagonal (fun i : Fin n ↦ Matrix.cyclicFourierRoot n ^ (i : ℕ)) * normalizedFourier n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    have hsum :
        ∑ x : Fin (m + 1),
          normalizedFourier (m + 1) i x * cyclicRightShift (m + 1) x j =
            normalizedFourier (m + 1) i (finRotate (m + 1) j) := by
      rw [Fintype.sum_eq_single (finRotate (m + 1) j)]
      · have hone :
            cyclicRightShift (m + 1) (finRotate (m + 1) j) j = (1 : ℂ) := by
              rw [cyclicRightShift_apply]
              simp
        calc
          normalizedFourier (m + 1) i (finRotate (m + 1) j) *
              cyclicRightShift (m + 1) (finRotate (m + 1) j) j
              =
              normalizedFourier (m + 1) i (finRotate (m + 1) j) * 1 := by rw [hone]
          _ = normalizedFourier (m + 1) i (finRotate (m + 1) j) := by simp
      · intro x hx
        have hzero : cyclicRightShift (m + 1) x j = (0 : ℂ) := by
          rw [cyclicRightShift_apply]
          rw [ite_eq_right hx]
        simp [hzero]
    rw [hsum]
    by_cases hj : j = Fin.last m
    · subst hj
      have hroot : Matrix.cyclicFourierRoot (m + 1) ^ (m + 1) = 1 := cyclicFourierRoot_pow_card (m + 1)
      have hrooti :
          Matrix.cyclicFourierRoot (m + 1) ^ ((i : ℕ) * (m + 1)) = 1 := by
        rw [Nat.mul_comm, pow_mul, hroot, one_pow]
      have hexp : (i : ℕ) + (i : ℕ) * m = (i : ℕ) * (m + 1) := by
        ring
      calc
        normalizedFourier (m + 1) i (finRotate (m + 1) (Fin.last m))
            = normalizedFourier (m + 1) i 0 := by
                simp
        _ = Matrix.cyclicFourierRoot (m + 1) ^ ((i : ℕ) * (m + 1)) / Real.sqrt (m + 1) := by
              simp [Matrix.normalizedFourier_apply, hrooti]
        _ = Matrix.cyclicFourierRoot (m + 1) ^ (i : ℕ) * normalizedFourier (m + 1) i (Fin.last m) := by
              rw [Matrix.normalizedFourier_apply, Fin.val_last]
              simp only [div_eq_mul_inv]
              rw [← hexp, pow_add]
              simp [mul_assoc]
    · have hrotate : (finRotate (m + 1) j : ℕ) = j + 1 := coe_finRotate_of_ne_last hj
      have hexp : (i : ℕ) * (j + 1) = (i : ℕ) * j + i := by
        ring
      calc
        normalizedFourier (m + 1) i (finRotate (m + 1) j)
            =
            Matrix.cyclicFourierRoot (m + 1) ^ ((i : ℕ) * ↑(finRotate (m + 1) j)) /
              Real.sqrt (m + 1) := by
                simpa using Matrix.normalizedFourier_apply (m + 1) i (finRotate (m + 1) j)
        _ = Matrix.cyclicFourierRoot (m + 1) ^ ((i : ℕ) * (j + 1)) / Real.sqrt (m + 1) := by
              rw [hrotate]
        _ = Matrix.cyclicFourierRoot (m + 1) ^ (i : ℕ) * normalizedFourier (m + 1) i j := by
              rw [Matrix.normalizedFourier_apply]
              simp only [div_eq_mul_inv]
              rw [hexp, pow_add]
              ring_nf
              simp
  calc
    cyclicRightShift n = (1 : Matrix (Fin n) (Fin n) ℂ) * cyclicRightShift n := by
            simp
    _ = ((normalizedFourier n)ᴴ * normalizedFourier n) * cyclicRightShift n := by
          rw [Matrix.normalizedFourier_conjTranspose_mul]
    _ = (normalizedFourier n)ᴴ * (normalizedFourier n * cyclicRightShift n) := by
          simp [Matrix.mul_assoc]
    _ =
        (normalizedFourier n)ᴴ *
          (diagonal (fun i : Fin n ↦ Matrix.cyclicFourierRoot n ^ (i : ℕ)) * normalizedFourier n) := by
          rw [hmul]
    _ =
        (normalizedFourier n)ᴴ *
          diagonal (fun i : Fin n ↦ Matrix.cyclicFourierRoot n ^ (i : ℕ)) *
          normalizedFourier n := by
          simp [Matrix.mul_assoc]

/-- In the normalized Fourier basis, the `m`th power of the cyclic right shift is diagonal,
with entries the `m`th powers of the cyclic Fourier spectrum. -/
lemma cyclicRightShift_pow_eq_fourierDiagonal
    (n : ℕ) [NeZero n] (m : ℕ) :
    (cyclicRightShift n ^ m) =
      (normalizedFourier n)ᴴ *
        diagonal (fun i : Fin n ↦ (cyclicFourierSpectrum n i) ^ m) *
        normalizedFourier n := by
  induction m with
  | zero =>
      -- At exponent zero, both sides are the identity matrix.
      simp [Matrix.normalizedFourier_conjTranspose_mul]
  | succ m ih =>
      -- Insert the diagonal form of one more shift and collapse the unitary middle factor.
      calc
        cyclicRightShift n ^ (m + 1) = cyclicRightShift n ^ m * cyclicRightShift n := by
                  rw [pow_succ]
        _ =
            ((normalizedFourier n)ᴴ *
                diagonal (fun i : Fin n ↦ (cyclicFourierSpectrum n i) ^ m) *
                normalizedFourier n) *
              ((normalizedFourier n)ᴴ *
                diagonal (fun i : Fin n ↦ cyclicFourierSpectrum n i) *
                normalizedFourier n) := by
                rw [ih, cyclicRightShift_eq_fourierDiagonal]
        _ =
            (normalizedFourier n)ᴴ *
              diagonal (fun i : Fin n ↦ (cyclicFourierSpectrum n i) ^ m) *
                (normalizedFourier n * (normalizedFourier n)ᴴ) *
                  diagonal (fun i : Fin n ↦ cyclicFourierSpectrum n i) *
                  normalizedFourier n := by
                    simp [Matrix.mul_assoc]
        _ =
            (normalizedFourier n)ᴴ *
              diagonal (fun i : Fin n ↦ (cyclicFourierSpectrum n i) ^ m) *
                diagonal (fun i : Fin n ↦ cyclicFourierSpectrum n i) *
                normalizedFourier n := by
                  rw [normalizedFourier_mul_conjTranspose]
                  simp [Matrix.mul_assoc]
        _ =
            (normalizedFourier n)ᴴ *
              (diagonal (fun i : Fin n ↦ (cyclicFourierSpectrum n i) ^ m) *
                diagonal (fun i : Fin n ↦ cyclicFourierSpectrum n i)) *
              normalizedFourier n := by
                  simp [Matrix.mul_assoc]
        _ =
            (normalizedFourier n)ᴴ *
              diagonal (fun i : Fin n ↦ (cyclicFourierSpectrum n i) ^ (m + 1)) *
              normalizedFourier n := by
                rw [Matrix.diagonal_mul_diagonal]
                simp [Matrix.mul_assoc, pow_succ]

/-- The circulant generated by `t`, scaled by `1 / √n`, has the normalized discrete Fourier
transform of `t` as its diagonal in the normalized Fourier basis. -/
theorem smul_circulant_eq_normalizedFourier_diagonal
    (n : ℕ) [NeZero n] (t : Fin n → ℂ) :
    ((1 / Real.sqrt n : ℂ) • circulant t) =
      (normalizedFourier n)ᴴ * diagonal (normalizedDFT n t) * normalizedFourier n := by
  -- Expand the circulant matrix in the right-shift basis, diagonalize each basis element, and
  -- reassemble the diagonal entries into the DFT of the generating vector.
  calc
    ((1 / Real.sqrt n : ℂ) • circulant t)
        = ((1 / Real.sqrt n : ℂ) •
            ∑ j : Fin n, t j • ((cyclicRightShift n) ^ (j : ℕ))) := by
              rw [circulant_eq_sum_cyclicRightShift_pow]
    _ =
        ∑ j : Fin n, t j •
          ((1 / Real.sqrt n : ℂ) •
            ((cyclicRightShift n) ^ (j : ℕ))) := by
              simp [Finset.smul_sum, smul_smul, mul_comm]
    _ =
        ∑ j : Fin n, t j •
          ((normalizedFourier n)ᴴ *
            diagonal (fun i : Fin n ↦
              (1 / Real.sqrt n : ℂ) * (cyclicFourierSpectrum n i) ^ (j : ℕ)) *
              normalizedFourier n) := by
                refine Finset.sum_congr rfl ?_
                intro j _
                rw [cyclicRightShift_pow_eq_fourierDiagonal]
                apply congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ t j • M)
                calc
                  ((1 / Real.sqrt n : ℂ) •
                      (((normalizedFourier n)ᴴ *
                          diagonal (fun i : Fin n ↦
                            (cyclicFourierSpectrum n i) ^ (j : ℕ))) *
                        normalizedFourier n))
                      =
                      (((1 / Real.sqrt n : ℂ) •
                          ((normalizedFourier n)ᴴ *
                            diagonal (fun i : Fin n ↦
                              (cyclicFourierSpectrum n i) ^ (j : ℕ)))) *
                        normalizedFourier n) := by
                          rw [smul_mul_assoc]
                  _ =
                      (((normalizedFourier n)ᴴ *
                          ((1 / Real.sqrt n : ℂ) •
                            diagonal (fun i : Fin n ↦
                              (cyclicFourierSpectrum n i) ^ (j : ℕ)))) *
                        normalizedFourier n) := by
                          rw [Matrix.mul_smul]
                  _ =
                      ((normalizedFourier n)ᴴ *
                        diagonal (fun i : Fin n ↦
                          (1 / Real.sqrt n : ℂ) * (cyclicFourierSpectrum n i) ^ (j : ℕ)) *
                          normalizedFourier n) := by
                            rw [← Matrix.diagonal_smul]
                            rfl
    _ =
        (normalizedFourier n)ᴴ *
          (∑ j : Fin n,
            t j • diagonal (fun i : Fin n ↦
              (1 / Real.sqrt n : ℂ) * (cyclicFourierSpectrum n i) ^ (j : ℕ))) *
              normalizedFourier n := by
                calc
                  ∑ j : Fin n, t j •
                      ((normalizedFourier n)ᴴ *
                        diagonal (fun i : Fin n ↦
                          (1 / Real.sqrt n : ℂ) * (cyclicFourierSpectrum n i) ^ (j : ℕ)) *
                          normalizedFourier n)
                      =
                      ∑ j : Fin n,
                        ((normalizedFourier n)ᴴ *
                          (t j • diagonal
                            (fun i : Fin n ↦
                              (1 / Real.sqrt n : ℂ) *
                                (cyclicFourierSpectrum n i) ^ (j : ℕ)))) *
                          normalizedFourier n := by
                            refine Finset.sum_congr rfl ?_
                            intro j _
                            calc
                              t j •
                                  (((normalizedFourier n)ᴴ *
                                      diagonal
                                        (fun i : Fin n ↦
                                          (1 / Real.sqrt n : ℂ) *
                                            (cyclicFourierSpectrum n i) ^ (j : ℕ))) *
                                    normalizedFourier n)
                                  =
                                  (t j •
                                      ((normalizedFourier n)ᴴ *
                                        diagonal
                                          (fun i : Fin n ↦
                                            (1 / Real.sqrt n : ℂ) *
                                              (cyclicFourierSpectrum n i) ^ (j : ℕ)))) *
                                    normalizedFourier n := by
                                      rw [smul_mul_assoc]
                              _ =
                                  (((normalizedFourier n)ᴴ *
                                      (t j •
                                        diagonal
                                          (fun i : Fin n ↦
                                            (1 / Real.sqrt n : ℂ) *
                                              (cyclicFourierSpectrum n i) ^ (j : ℕ)))) *
                                    normalizedFourier n) := by
                                      rw [Matrix.mul_smul]
                  _ =
                      (normalizedFourier n)ᴴ *
                        (∑ j : Fin n,
                          t j • diagonal
                            (fun i : Fin n ↦
                              (1 / Real.sqrt n : ℂ) * (cyclicFourierSpectrum n i) ^ (j : ℕ))) *
                          normalizedFourier n := by
                            calc
                              ∑ j : Fin n,
                                  (((normalizedFourier n)ᴴ *
                                      (t j •
                                        diagonal
                                          (fun i : Fin n ↦
                                            (1 / Real.sqrt n : ℂ) *
                                              (cyclicFourierSpectrum n i) ^ (j : ℕ)))) *
                                    normalizedFourier n)
                                  =
                                  (∑ j : Fin n,
                                      ((normalizedFourier n)ᴴ *
                                        (t j •
                                          diagonal
                                            (fun i : Fin n ↦
                                              (1 / Real.sqrt n : ℂ) *
                                                (cyclicFourierSpectrum n i) ^ (j : ℕ))))) *
                                    normalizedFourier n := by
                                      rw [Finset.sum_mul]
                              _ =
                                  (normalizedFourier n)ᴴ *
                                    (∑ j : Fin n,
                                      t j •
                                        diagonal
                                          (fun i : Fin n ↦
                                            (1 / Real.sqrt n : ℂ) *
                                              (cyclicFourierSpectrum n i) ^ (j : ℕ))) *
                                    normalizedFourier n := by
                                      rw [Finset.mul_sum]
    _ = (normalizedFourier n)ᴴ * diagonal (normalizedDFT n t) * normalizedFourier n := by
          congr 2
          ext i k
          by_cases hik : i = k
          · subst hik
            rw [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.normalizedDFT_apply]
            simp [Matrix.normalizedFourier_apply, cyclicFourierSpectrum_apply, div_eq_mul_inv,
              pow_mul, mul_comm]
          · rw [Matrix.sum_apply]
            simp [hik]

/-- For nonzero `n`, the action of the circulant generated by `t` on `f`, scaled by
`1 / √n`, equals the normalized inverse DFT of the pointwise product of their
normalized DFTs. -/
theorem smul_circulant_mulVec_eq_normalizedInvDFT
    (n : ℕ) [NeZero n] (t f : Fin n → ℂ) :
    ((1 / Real.sqrt n : ℂ) • (circulant t *ᵥ f)) =
      normalizedInvDFT n (normalizedDFT n t * normalizedDFT n f) := by
  calc
    ((1 / Real.sqrt n : ℂ) • (circulant t *ᵥ f))
        = (((1 / Real.sqrt n : ℂ) • circulant t) *ᵥ f) := by
            rw [Matrix.smul_mulVec]
    _ = ((normalizedFourier n)ᴴ * diagonal (normalizedDFT n t) * normalizedFourier n) *ᵥ f := by
          rw [smul_circulant_eq_normalizedFourier_diagonal n t]
    _ = (normalizedFourier n)ᴴ *ᵥ
          (diagonal (normalizedDFT n t) *ᵥ (normalizedFourier n *ᵥ f)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (normalizedFourier n)ᴴ *ᵥ (normalizedDFT n t * normalizedDFT n f) := by
          congr 1
          ext i
          simp only [normalizedDFT, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Pi.mul_apply]
    _ = normalizedInvDFT n (normalizedDFT n t * normalizedDFT n f) := by
          rfl

/-- For nonzero `n`, the discrete convolution of `f` with the periodic extension
of `t`, scaled by `1 / √n`, equals the normalized inverse DFT of the pointwise
product of the normalized DFTs of `t` and `f`. -/
theorem smul_discreteConvolution_periodicExtension_eq_normalizedInvDFT
    (n : ℕ) [NeZero n] (t f : Fin n → ℂ) :
    ((1 / Real.sqrt n : ℂ) • discreteConvolution (Function.periodicExtensionOfNeZero t) f) =
      normalizedInvDFT n (normalizedDFT n t * normalizedDFT n f) := by
  rw [discreteConvolution_def, toeplitzByDiag_periodicExtension_eq_circulant]
  exact smul_circulant_mulVec_eq_normalizedInvDFT n t f

/-- At nonzero length, convolution with the periodic extension of `t` equals the
inverse DFT of the pointwise product of the unnormalized DFTs of `t` and `f`. -/
theorem discreteConvolution_periodicExtension_eq_inverseDFT
    (n : ℕ) [NeZero n] (t f : Fin n → ℂ) :
    discreteConvolution (Function.periodicExtensionOfNeZero t) f =
      inverseDFT n (unnormalizedDFT n t * unnormalizedDFT n f) := by
  have hsqrt : (Real.sqrt n : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.2 (Nat.cast_pos.mpr (Nat.pos_of_neZero n))
  have hsqrt_sq : ((Real.sqrt n : ℂ) * Real.sqrt n) = n := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hscaled :=
    congrArg ((Real.sqrt n : ℂ) • ·)
      (smul_discreteConvolution_periodicExtension_eq_normalizedInvDFT n t f)
  rw [one_div, smul_smul, mul_inv_cancel₀ hsqrt, one_smul] at hscaled
  have hforward :
      unnormalizedDFT n t * unnormalizedDFT n f =
        (n : ℂ) • (normalizedDFT n t * normalizedDFT n f) := by
    ext i
    simp only [Pi.mul_apply, unnormalizedDFT_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hsqrt_sq]
    ring
  have hinverse : ((Real.sqrt n : ℂ)⁻¹ * (n : ℂ)) = (Real.sqrt n : ℂ) := by
    rw [← hsqrt_sq, ← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]
  rw [hforward, inverseDFT_def, LinearMap.smul_apply, map_smul, smul_smul, hinverse]
  exact hscaled

/-- At nonzero length `n`, the unnormalized Fourier formula for discrete convolution
with the periodic extension of `t` is equivalent to the normalized Fourier formula
for the same convolution scaled by `1 / √n`. Both formulas use the pointwise product
of the forward transforms of `t` and `f`. -/
theorem discreteConvolution_periodicExtension_normalization_iff
    (n : ℕ) [NeZero n] (t f : Fin n → ℂ) :
    discreteConvolution (Function.periodicExtensionOfNeZero t) f =
        inverseDFT n (unnormalizedDFT n t * unnormalizedDFT n f) ↔
      ((1 / Real.sqrt n : ℂ) • discreteConvolution (Function.periodicExtensionOfNeZero t) f) =
        normalizedInvDFT n (normalizedDFT n t * normalizedDFT n f) :=
  ⟨fun _ ↦ smul_discreteConvolution_periodicExtension_eq_normalizedInvDFT n t f,
    fun _ ↦ discreteConvolution_periodicExtension_eq_inverseDFT n t f⟩

/-- At nonzero length, the normalized Fourier matrix diagonalizes the circulant generated by
`c`, with the unnormalized discrete Fourier transform of `c` on the diagonal. -/
theorem circulant_eq_normalizedFourier_diagonal
    (n : ℕ) [NeZero n] (c : Fin n → ℂ) :
    circulant c =
      (normalizedFourier n)ᴴ * diagonal (unnormalizedDFT n c) * normalizedFourier n := by
  have hsqrt : (Real.sqrt n : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.2 (show (0 : ℝ) < n by exact_mod_cast Nat.pos_of_neZero n)
  calc
    circulant c = (Real.sqrt n : ℂ) • ((1 / Real.sqrt n : ℂ) • circulant c) := by
      rw [one_div, smul_smul, mul_inv_cancel₀ hsqrt, one_smul]
    _ = (Real.sqrt n : ℂ) •
        ((normalizedFourier n)ᴴ * diagonal (normalizedDFT n c) * normalizedFourier n) := by
      rw [smul_circulant_eq_normalizedFourier_diagonal]
    _ = (normalizedFourier n)ᴴ * diagonal ((Real.sqrt n : ℂ) • normalizedDFT n c) *
        normalizedFourier n := by
      simp [Matrix.diagonal_smul, Matrix.mul_assoc]
    _ = (normalizedFourier n)ᴴ * diagonal (unnormalizedDFT n c) * normalizedFourier n := by
      rw [unnormalizedDFT_def, LinearMap.smul_apply]

/-- The complex spectrum of the circulant generated by `c` equals the spectrum of the
diagonal matrix with the unnormalized discrete Fourier transform of `c` on its diagonal. -/
theorem spectrum_circulant_eq_spectrum_diagonal_unnormalizedDFT
    {n : ℕ} [NeZero n] (c : Fin n → ℂ) :
    spectrum ℂ (circulant c) = spectrum ℂ (diagonal (unnormalizedDFT n c)) := by
  let u : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    ⟨normalizedFourier n, (normalizedFourier n)ᴴ,
      normalizedFourier_mul_conjTranspose n, normalizedFourier_conjTranspose_mul n⟩
  rw [circulant_eq_normalizedFourier_diagonal n c]
  exact spectrum.units_conjugate' (u := u)

/-- A complex number is an eigenvalue of the circulant generated by `c` precisely when it
occurs among the unnormalized discrete Fourier coefficients of `c`. -/
theorem circulant_hasEigenvalue_iff_mem_range_unnormalizedDFT
    {n : ℕ} [NeZero n] (c : Fin n → ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (toLin' (circulant c)) μ ↔ μ ∈ Set.range (unnormalizedDFT n c) := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum_toLin',
    spectrum_circulant_eq_spectrum_diagonal_unnormalizedDFT, spectrum_diagonal]

/-- The circulant generated by `c` acts on column `i` of the conjugate transpose of the
normalized Fourier matrix by scaling it by the unnormalized Fourier coefficient at `i`. -/
theorem circulant_mulVec_normalizedFourier_conjTranspose_col
    {n : ℕ} [NeZero n] (c : Fin n → ℂ) (i : Fin n) :
    circulant c *ᵥ ((normalizedFourier n)ᴴ).col i =
      (unnormalizedDFT n c i) • ((normalizedFourier n)ᴴ).col i := by
  let F : Matrix (Fin n) (Fin n) ℂ := normalizedFourier n
  let d : Fin n → ℂ := unnormalizedDFT n c
  have hFFh : F * Fᴴ = 1 := normalizedFourier_mul_conjTranspose n
  have hsingle : Pi.single i (d i * 1) = d i • Pi.single i (1 : ℂ) :=
    by simpa only [smul_eq_mul] using Pi.single_smul' i (d i) (1 : ℂ)
  -- The column is the image of the corresponding coordinate vector under the adjoint.
  calc
    circulant c *ᵥ ((normalizedFourier n)ᴴ).col i
        = (circulant c * Fᴴ) *ᵥ Pi.single i (1 : ℂ) := by
            rw [← mulVec_mulVec, mulVec_single_one]
    _ = ((Fᴴ * diagonal d * F) * Fᴴ) *ᵥ Pi.single i (1 : ℂ) := by
          rw [circulant_eq_normalizedFourier_diagonal n c]
    _ = (Fᴴ * diagonal d) *ᵥ Pi.single i (1 : ℂ) := by
          simp only [Matrix.mul_assoc, hFFh, mul_one]
    _ = Fᴴ *ᵥ Pi.single i (d i * 1) := by
          rw [← mulVec_mulVec, diagonal_mulVec_single]
    _ = d i • (Fᴴ *ᵥ Pi.single i (1 : ℂ)) := by
          rw [hsingle, mulVec_smul]
    _ = (unnormalizedDFT n c i) • ((normalizedFourier n)ᴴ).col i := by
          rw [mulVec_single_one]

/-- Column `i` of the conjugate transpose of the normalized Fourier matrix is an eigenvector
of the circulant generated by `c` with eigenvalue the unnormalized Fourier coefficient at `i`. -/
theorem circulant_hasEigenvector_normalizedFourier_conjTranspose_col
    {n : ℕ} [NeZero n] (c : Fin n → ℂ) (i : Fin n) :
    Module.End.HasEigenvector (toLin' (circulant c)) (unnormalizedDFT n c i)
      (((normalizedFourier n)ᴴ).col i) := by
  refine ⟨?_, normalizedFourier_conjTranspose_col_ne_zero i⟩
  rw [Module.End.mem_eigenspace_iff, toLin'_apply]
  exact circulant_mulVec_normalizedFourier_conjTranspose_col c i

/-- At nonzero length, applying the circulant generated by `c` to `f` equals the inverse
DFT of the pointwise product of the unnormalized DFTs of `c` and `f`. -/
theorem circulant_mulVec_eq_inverseDFT
    (n : ℕ) [NeZero n] (c f : Fin n → ℂ) :
    circulant c *ᵥ f = inverseDFT n (unnormalizedDFT n c * unnormalizedDFT n f) := by
  simpa [discreteConvolution_def, toeplitzByDiag_periodicExtension_eq_circulant] using
    (discreteConvolution_periodicExtension_eq_inverseDFT n c f)

/-- At nonzero length, the circulant generated by `c` is nonsingular exactly when every
coefficient of the unnormalized discrete Fourier transform of `c` is nonzero. -/
theorem isUnit_circulant_iff_unnormalizedDFT_ne_zero
    (n : ℕ) [NeZero n] (c : Fin n → ℂ) :
    IsUnit (circulant c) ↔ ∀ i : Fin n, unnormalizedDFT n c i ≠ 0 := by
  rw [circulant_eq_normalizedFourier_diagonal]
  have h_fourier : IsUnit (normalizedFourier n) := by
    exact IsUnit.of_mul_eq_one _ (normalizedFourier_mul_conjTranspose n)
  have h_fourierH : IsUnit ((normalizedFourier n)ᴴ) := by
    exact IsUnit.of_mul_eq_one _ (normalizedFourier_conjTranspose_mul n)
  simpa [h_fourier.unit_spec, h_fourierH.unit_spec] using
    (show IsUnit
        (((h_fourierH.unit : Matrix (Fin n) (Fin n) ℂ) * diagonal (unnormalizedDFT n c)) *
          h_fourier.unit) ↔
          ∀ i : Fin n, unnormalizedDFT n c i ≠ 0 from by
      rw [Units.isUnit_mul_units, Units.isUnit_units_mul, Matrix.isUnit_diagonal, Pi.isUnit_iff]
      simp [isUnit_iff_ne_zero])

/-- At nonzero length, the inverse of a nonsingular circulant generated by `c` has the
reciprocals of the unnormalized DFT coefficients of `c` on its diagonal in the normalized
Fourier basis. -/
theorem circulant_inv_eq_normalizedFourier_diagonal
    (n : ℕ) [NeZero n] (c : Fin n → ℂ) (h_nonsingular : IsUnit (circulant c)) :
    (circulant c)⁻¹ =
      (normalizedFourier n)ᴴ *
        diagonal (fun i ↦ (unnormalizedDFT n c i)⁻¹) *
        normalizedFourier n := by
  have h_dft : ∀ i : Fin n, unnormalizedDFT n c i ≠ 0 :=
    (isUnit_circulant_iff_unnormalizedDFT_ne_zero n c).mp h_nonsingular
  have hdiag :
      diagonal (unnormalizedDFT n c) * diagonal (fun i ↦ (unnormalizedDFT n c i)⁻¹) =
        (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    rw [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      exact mul_inv_cancel₀ (h_dft i)
    · simp [hij]
  apply Matrix.inv_eq_right_inv
  calc
    circulant c *
        ((normalizedFourier n)ᴴ * diagonal (fun i ↦ (unnormalizedDFT n c i)⁻¹) *
          normalizedFourier n) =
          ((normalizedFourier n)ᴴ * diagonal (unnormalizedDFT n c) * normalizedFourier n) *
            ((normalizedFourier n)ᴴ * diagonal (fun i ↦ (unnormalizedDFT n c i)⁻¹) * normalizedFourier n) := by
          rw [circulant_eq_normalizedFourier_diagonal]
    _ =
        (normalizedFourier n)ᴴ *
          (diagonal (unnormalizedDFT n c) * diagonal (fun i ↦ (unnormalizedDFT n c i)⁻¹)) *
          normalizedFourier n := by
          calc
            ((normalizedFourier n)ᴴ * diagonal (unnormalizedDFT n c) * normalizedFourier n) *
                ((normalizedFourier n)ᴴ * diagonal (fun i ↦ (unnormalizedDFT n c i)⁻¹) * normalizedFourier n)
                =
                  (normalizedFourier n)ᴴ * diagonal (unnormalizedDFT n c) *
                    (normalizedFourier n * (normalizedFourier n)ᴴ) *
                    diagonal (fun i ↦ (unnormalizedDFT n c i)⁻¹) *
                    normalizedFourier n := by
                      simp [Matrix.mul_assoc]
            _ =
                  (normalizedFourier n)ᴴ * diagonal (unnormalizedDFT n c) * 1 *
                    diagonal (fun i ↦ (unnormalizedDFT n c i)⁻¹) *
                    normalizedFourier n := by
                      rw [normalizedFourier_mul_conjTranspose]
            _ =
                  (normalizedFourier n)ᴴ *
                    (diagonal (unnormalizedDFT n c) * diagonal (fun i ↦ (unnormalizedDFT n c i)⁻¹)) *
                    normalizedFourier n := by
                      simp [Matrix.mul_assoc]
    _ = 1 := by
          rw [hdiag]
          simp [normalizedFourier_conjTranspose_mul]

/-- After computing the circulant-extension product by the
inverse DFT formula and reindexing by `finSumFinEquiv.symm`, one
recovers the block vector whose leading `n` entries are
`(Matrix.toeplitzByDiag n t) *ᵥ v` and whose trailing `n` entries are the
companion block product. -/
theorem circulantExtension_inverseDFT_mul_unnormalizedDFT
    (n : ℕ) [NeZero n] (t : ℤ → ℂ) (v : Fin n → ℂ) :
    (fun x : Fin n ⊕ Fin n ↦
      Matrix.inverseDFT (2 * n)
        (Matrix.unnormalizedDFT (2 * n) (Matrix.circulantExtensionVector n t) *
          Matrix.unnormalizedDFT (2 * n) (Fin.zeroPadDouble n v))
        (((finCongr (two_mul n)).trans finSumFinEquiv.symm).symm x)) =
      Sum.elim
        ((Matrix.toeplitzByDiag n t) *ᵥ v)
        ((Matrix.toeplitzByDiag n (Matrix.circulantExtensionOffDiag n t)) *ᵥ v) := by
  -- Keep the FFT identity in the original `Fin (2 * n)` coordinates before transporting it.
  let e : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
    (finCongr (two_mul n)).trans finSumFinEquiv.symm
  have hcirculant :
      Matrix.circulant (Matrix.circulantExtensionVector n t) *ᵥ Fin.zeroPadDouble n v =
        Matrix.inverseDFT (2 * n)
          (Matrix.unnormalizedDFT (2 * n) (Matrix.circulantExtensionVector n t) *
            Matrix.unnormalizedDFT (2 * n) (Fin.zeroPadDouble n v)) := by
    exact Matrix.circulant_mulVec_eq_inverseDFT (2 * n)
      (Matrix.circulantExtensionVector n t) (Fin.zeroPadDouble n v)
  have hzeroPad :
      (Sum.elim v 0) ∘ e = Fin.zeroPadDouble n v := by
    -- Reexpress the padded vector in the sum-indexed coordinates used by the block matrix.
    ext x
    simpa [e] using (congrArg
      (fun f : Fin n ⊕ Fin n → ℂ ↦ f (e x))
      (Fin.zeroPadDouble_reindex_eq_sumElim n v)).symm
  have hreindexMul :
      Matrix.reindex e e (Matrix.circulant (Matrix.circulantExtensionVector n t)) *ᵥ Sum.elim v 0 =
        (fun x : Fin n ⊕ Fin n ↦
          Matrix.inverseDFT (2 * n)
            (Matrix.unnormalizedDFT (2 * n) (Matrix.circulantExtensionVector n t) *
              Matrix.unnormalizedDFT (2 * n) (Fin.zeroPadDouble n v))
            (e.symm x)) := by
    -- Transport the circulant-product identity through the same row/column equivalence.
    calc
      Matrix.reindex e e (Matrix.circulant (Matrix.circulantExtensionVector n t)) *ᵥ Sum.elim v 0
          = (Matrix.circulant (Matrix.circulantExtensionVector n t) *ᵥ ((Sum.elim v 0) ∘ e)) ∘ e.symm := by
              simpa [Matrix.reindex_apply, e] using
                (Matrix.submatrix_mulVec_equiv
                  (Matrix.circulant (Matrix.circulantExtensionVector n t)) (Sum.elim v 0) e.symm e.symm)
      _ = (Matrix.circulant (Matrix.circulantExtensionVector n t) *ᵥ Fin.zeroPadDouble n v) ∘ e.symm := by
            rw [hzeroPad]
      _ = (fun x : Fin n ⊕ Fin n ↦
            Matrix.inverseDFT (2 * n)
              (Matrix.unnormalizedDFT (2 * n) (Matrix.circulantExtensionVector n t) *
                Matrix.unnormalizedDFT (2 * n) (Fin.zeroPadDouble n v))
              (e.symm x)) := by
            ext x
            simpa [e] using congrArg
              (fun f : Fin (2 * n) → ℂ ↦ f (e.symm x))
              hcirculant
  -- Finish by replacing the reindexed circulant with its block form and then
  -- use the block mulVec calculation.
  calc
    (fun x : Fin n ⊕ Fin n ↦
      Matrix.inverseDFT (2 * n)
        (Matrix.unnormalizedDFT (2 * n) (Matrix.circulantExtensionVector n t) *
          Matrix.unnormalizedDFT (2 * n) (Fin.zeroPadDouble n v))
        (((finCongr (two_mul n)).trans finSumFinEquiv.symm).symm x))
        =
      Matrix.reindex e e (Matrix.circulant (Matrix.circulantExtensionVector n t)) *ᵥ Sum.elim v 0 := by
        simpa [e] using hreindexMul.symm
    _ =
      Matrix.fromBlocks
        (Matrix.toeplitzByDiag n t)
        (Matrix.toeplitzByDiag n (Matrix.circulantExtensionOffDiag n t))
        (Matrix.toeplitzByDiag n (Matrix.circulantExtensionOffDiag n t))
        (Matrix.toeplitzByDiag n t) *ᵥ Sum.elim v 0 := by
          rw [Matrix.circulantExtension_reindex_eq_fromBlocks]
    _ =
      Sum.elim
        ((Matrix.toeplitzByDiag n t) *ᵥ v)
        ((Matrix.toeplitzByDiag n (Matrix.circulantExtensionOffDiag n t)) *ᵥ v) := by
          exact Matrix.circulantExtension_mulVec_zeroPad n t v

/-- Extracting the first `n` components of the
inverse DFT circulant-extension product recovers the Toeplitz
matrix-vector product `(Matrix.toeplitzByDiag n t) *ᵥ v`. -/
theorem circulantExtension_inverseDFT_leading_eq_toeplitz_mulVec
    (n : ℕ) [NeZero n] (t : ℤ → ℂ) (v : Fin n → ℂ) :
    (fun i : Fin n ↦
      Matrix.inverseDFT (2 * n)
        (Matrix.unnormalizedDFT (2 * n) (Matrix.circulantExtensionVector n t) *
          Matrix.unnormalizedDFT (2 * n) (Fin.zeroPadDouble n v))
        (((finCongr (two_mul n)).trans finSumFinEquiv.symm).symm (Sum.inl i))) =
      (Matrix.toeplitzByDiag n t) *ᵥ v := by
  -- Evaluate the block-vector identity on the leading summand.
  ext i
  simpa using congrArg
    (fun f : Fin n ⊕ Fin n → ℂ ↦ f (Sum.inl i))
    (Matrix.circulantExtension_inverseDFT_mul_unnormalizedDFT n t v)

/-- The normalized Fourier matrix intertwines the mth power of the cyclic right shift
with diagonal multiplication by the mth powers of the cyclic Fourier spectrum. -/
theorem normalizedFourier_mul_rightShift_pow (n : ℕ) [NeZero n] (m : ℕ) :
    Matrix.normalizedFourier n * (Matrix.circulantRightShift (α := ℂ) n ^ m) =
      Matrix.diagonal (fun i ↦ Matrix.cyclicFourierSpectrum n i ^ m) * Matrix.normalizedFourier n := by
  rw [circulantRightShift_eq_cyclicRightShift, cyclicRightShift_pow_eq_fourierDiagonal]
  simp only [← Matrix.mul_assoc, normalizedFourier_mul_conjTranspose, one_mul]

/-- The normalized Fourier matrix intertwines the circulant right shift
with diagonal multiplication by the cyclic Fourier spectrum. -/
theorem normalizedFourier_mul_rightShift (n : ℕ) [NeZero n] :
    Matrix.normalizedFourier n * Matrix.circulantRightShift (α := ℂ) n =
      Matrix.diagonal (Matrix.cyclicFourierSpectrum n) * Matrix.normalizedFourier n := by
  simpa only [pow_one] using normalizedFourier_mul_rightShift_pow n 1

/-- The Kronecker Fourier matrix diagonalizes the circulant for one wrapped offset,
with diagonal entries given by the separated cyclic Fourier spectra. -/
private theorem kroneckerFourier_mul_circulant_single
    (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] (j : Fin n_y) (i : Fin n_x) :
    ((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x)) *
        Matrix.circulant (Pi.single (j, i) (1 : ℂ)) =
      Matrix.diagonal (fun q : Fin n_y × Fin n_x ↦
          Matrix.cyclicFourierSpectrum n_y q.1 ^ (j : ℕ) *
            Matrix.cyclicFourierSpectrum n_x q.2 ^ (i : ℕ)) *
        ((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x)) := by
  rw [circulant_single_prod_eq_kronecker_shift_pow n_x n_y]
  calc
    ((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x)) *
        (((Matrix.circulantRightShift (α := ℂ) n_y) ^ (j : ℕ)) ⊗ₖ
          ((Matrix.circulantRightShift (α := ℂ) n_x) ^ (i : ℕ)))
      =
        (Matrix.normalizedFourier n_y * ((Matrix.circulantRightShift (α := ℂ) n_y) ^ (j : ℕ))) ⊗ₖ
          (Matrix.normalizedFourier n_x * ((Matrix.circulantRightShift (α := ℂ) n_x) ^ (i : ℕ))) := by
            rw [Matrix.mul_kronecker_mul]
    _ =
        (Matrix.diagonal (fun q : Fin n_y ↦ Matrix.cyclicFourierSpectrum n_y q ^ (j : ℕ)) *
            Matrix.normalizedFourier n_y) ⊗ₖ
          (Matrix.diagonal (fun q : Fin n_x ↦ Matrix.cyclicFourierSpectrum n_x q ^ (i : ℕ)) *
            Matrix.normalizedFourier n_x) := by
              rw [normalizedFourier_mul_rightShift_pow,
                normalizedFourier_mul_rightShift_pow]
    _ =
        (Matrix.diagonal (fun q : Fin n_y ↦ Matrix.cyclicFourierSpectrum n_y q ^ (j : ℕ)) ⊗ₖ
            Matrix.diagonal (fun q : Fin n_x ↦ Matrix.cyclicFourierSpectrum n_x q ^ (i : ℕ))) *
          ((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x)) := by
            rw [← Matrix.mul_kronecker_mul]
    _ =
        Matrix.diagonal (fun q : Fin n_y × Fin n_x ↦
            Matrix.cyclicFourierSpectrum n_y q.1 ^ (j : ℕ) *
              Matrix.cyclicFourierSpectrum n_x q.2 ^ (i : ℕ)) *
          ((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x)) := by
            rw [Matrix.diagonal_kronecker_diagonal]

/-- The diagonal matrix formed from the column-stacked unnormalized two-dimensional DFT
is the sum of the separated spectrum diagonals weighted by the generator entries. -/
private theorem sum_smul_spectraDiagonal_eq
    (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] (t : Matrix (Fin n_x) (Fin n_y) ℂ) :
    ∑ p : Fin n_y × Fin n_x,
      t p.2 p.1 • Matrix.diagonal (fun q : Fin n_y × Fin n_x ↦
        Matrix.cyclicFourierSpectrum n_y q.1 ^ (p.1 : ℕ) *
          Matrix.cyclicFourierSpectrum n_x q.2 ^ (p.2 : ℕ)) =
      Matrix.diagonal (Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t)) := by
  ext q r
  by_cases hqr : q = r
  · subst hqr
    rw [Matrix.sum_apply, Matrix.diagonal_apply]
    simpa [Matrix.diagonal_apply] using (vec_unnormalizedDFT2D_apply_sum n_x n_y t q).symm
  · -- Off the diagonal, every diagonal basis term vanishes.
    simp [Matrix.sum_apply, hqr]

/-- The Kronecker Fourier matrix diagonalizes the block-circulant matrix generated by
a rectangular array, with the column-stacked unnormalized DFT on the diagonal. -/
theorem kroneckerFourier_mul_bccb
    (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] (t : Matrix (Fin n_x) (Fin n_y) ℂ) :
    ((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x)) * Matrix.bccb t =
      Matrix.diagonal (Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t)) *
        ((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x)) := by
  rw [Matrix.bccb_eq_circulant_vec]
  calc
    ((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x)) * Matrix.circulant t.vec
      =
        ((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x)) *
          ∑ p : Fin n_y × Fin n_x, t p.2 p.1 • Matrix.circulant (Pi.single p (1 : ℂ)) := by
            exact congrArg
              (fun C ↦ ((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x)) * C)
              (sum_smul_circulant_single_eq t.vec).symm
    _ =
        ∑ p : Fin n_y × Fin n_x,
          t p.2 p.1 •
            (((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x)) *
              Matrix.circulant (Pi.single p (1 : ℂ))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Matrix.mul_smul]
    _ =
        ∑ p : Fin n_y × Fin n_x,
          t p.2 p.1 •
            (Matrix.diagonal (fun q : Fin n_y × Fin n_x ↦
              Matrix.cyclicFourierSpectrum n_y q.1 ^ (p.1 : ℕ) *
                Matrix.cyclicFourierSpectrum n_x q.2 ^ (p.2 : ℕ)) *
              ((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x))) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rcases p with ⟨j, i⟩
              rw [kroneckerFourier_mul_circulant_single]
    _ =
        (∑ p : Fin n_y × Fin n_x,
          t p.2 p.1 • Matrix.diagonal (fun q : Fin n_y × Fin n_x ↦
            Matrix.cyclicFourierSpectrum n_y q.1 ^ (p.1 : ℕ) *
              Matrix.cyclicFourierSpectrum n_x q.2 ^ (p.2 : ℕ))) *
          ((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x)) := by
            simpa using
              (Matrix.sum_mul (s := Finset.univ)
                (f := fun p : Fin n_y × Fin n_x ↦
                  t p.2 p.1 • Matrix.diagonal (fun q : Fin n_y × Fin n_x ↦
                    Matrix.cyclicFourierSpectrum n_y q.1 ^ (p.1 : ℕ) *
                      Matrix.cyclicFourierSpectrum n_x q.2 ^ (p.2 : ℕ)))
                (((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x)))).symm
    _ =
        Matrix.diagonal (Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t)) *
          ((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x)) := by
            rw [sum_smul_spectraDiagonal_eq]

/-- Convolution with the periodic extension of a rectangular kernel equals the inverse
two-dimensional DFT of the Hadamard product of the unnormalized transforms. -/
theorem discreteConvolution2D_periodicExtension_eq_inverseDFT2D
    (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (t f : Matrix (Fin n_x) (Fin n_y) ℂ) :
    Matrix.discreteConvolution2D
        (Matrix.periodicExtension n_x.pos_of_neZero n_y.pos_of_neZero t) f =
      Matrix.inverseDFT2D n_x n_y
        (Matrix.hadamard (Matrix.unnormalizedDFT2D n_x n_y t) (Matrix.unnormalizedDFT2D n_x n_y f)) := by
  rw [← Matrix.vec_inj]
  rw [Matrix.vec_discreteConvolution2D,
    Matrix.bttb_periodicExtension_eq_bccb n_x.pos_of_neZero n_y.pos_of_neZero]
  let F : Matrix (Fin n_y × Fin n_x) (Fin n_y × Fin n_x) ℂ :=
    (Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x)
  let α : ℂ := (Real.sqrt n_x : ℂ) * Real.sqrt n_y
  have hsqrt_ne : α ≠ 0 := by
    have hx : (Real.sqrt n_x : ℂ) ≠ 0 := by
      exact_mod_cast
        (Real.sqrt_ne_zero'.2 (show (0 : ℝ) < n_x by exact_mod_cast Nat.pos_of_neZero n_x))
    have hy : (Real.sqrt n_y : ℂ) ≠ 0 := by
      exact_mod_cast
        (Real.sqrt_ne_zero'.2 (show (0 : ℝ) < n_y by exact_mod_cast Nat.pos_of_neZero n_y))
    exact mul_ne_zero hx hy
  have hunit : Fᴴ * F = 1 :=
    normalizedFourier_kronecker_conjTranspose_mul n_x n_y
  have hvec_fft_f : Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y f) = (α • F) *ᵥ f.vec := by
    simpa [F, α] using vec_unnormalizedDFT2D n_x n_y f
  have hvec_ifft2 :
      Matrix.vec
          (Matrix.inverseDFT2D n_x n_y
            (Matrix.hadamard (Matrix.unnormalizedDFT2D n_x n_y t) (Matrix.unnormalizedDFT2D n_x n_y f))) =
        Fᴴ *ᵥ
          (Matrix.diagonal (Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t)) *ᵥ (F *ᵥ f.vec)) := by
    calc
      Matrix.vec
          (Matrix.inverseDFT2D n_x n_y
            (Matrix.hadamard (Matrix.unnormalizedDFT2D n_x n_y t) (Matrix.unnormalizedDFT2D n_x n_y f)))
        = ((α⁻¹) • Fᴴ) *ᵥ
            Matrix.vec (Matrix.hadamard (Matrix.unnormalizedDFT2D n_x n_y t) (Matrix.unnormalizedDFT2D n_x n_y f)) := by
              simpa [F, α, Matrix.conjTranspose_kronecker] using
                vec_inverseDFT2D n_x n_y
                  (Matrix.hadamard (Matrix.unnormalizedDFT2D n_x n_y t) (Matrix.unnormalizedDFT2D n_x n_y f))
      _ =
          ((α⁻¹) • Fᴴ) *ᵥ
            (Matrix.diagonal (Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t)) *ᵥ
              Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y f)) := by
                rw [Matrix.vec_hadamard_eq_diagonal_mulVec]
      _ =
          ((α⁻¹) • Fᴴ) *ᵥ
            (Matrix.diagonal (Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t)) *ᵥ ((α • F) *ᵥ f.vec)) := by
              rw [hvec_fft_f]
      _ =
          ((α⁻¹) • Fᴴ) *ᵥ
            (Matrix.diagonal (Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t)) *ᵥ (α • (F *ᵥ f.vec))) := by
              have hinner : (α • F) *ᵥ f.vec = α • (F *ᵥ f.vec) := by
                rw [Matrix.smul_mulVec]
              rw [hinner]
      _ =
          ((α⁻¹) • Fᴴ) *ᵥ
            (α • (Matrix.diagonal (Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t)) *ᵥ (F *ᵥ f.vec))) := by
              have hdiag :
                  Matrix.diagonal (Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t)) *ᵥ (α • (F *ᵥ f.vec)) =
                    α • (Matrix.diagonal (Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t)) *ᵥ (F *ᵥ f.vec)) := by
                      rw [Matrix.mulVec_smul]
              rw [hdiag]
      _ = Fᴴ *ᵥ (Matrix.diagonal (Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t)) *ᵥ (F *ᵥ f.vec)) := by
            rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
            simp [hsqrt_ne]
  calc
    Matrix.bccb t *ᵥ f.vec = (1 * Matrix.bccb t) *ᵥ f.vec := by
      simp
    _ = ((Fᴴ * F) * Matrix.bccb t) *ᵥ f.vec := by
      rw [hunit]
    _ = (Fᴴ * (F * Matrix.bccb t)) *ᵥ f.vec := by
      simp [Matrix.mul_assoc]
    _ =
        (Fᴴ * (Matrix.diagonal (Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t)) * F)) *ᵥ f.vec := by
          rw [kroneckerFourier_mul_bccb]
    _ = (Fᴴ * Matrix.diagonal (Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t)) * F) *ᵥ f.vec := by
          simp [Matrix.mul_assoc]
    _ = Fᴴ *ᵥ (Matrix.diagonal (Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t)) *ᵥ (F *ᵥ f.vec)) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ =
        Matrix.vec
          (Matrix.inverseDFT2D n_x n_y
            (Matrix.hadamard (Matrix.unnormalizedDFT2D n_x n_y t) (Matrix.unnormalizedDFT2D n_x n_y f))) := by
              simpa using hvec_ifft2.symm

end Matrix
