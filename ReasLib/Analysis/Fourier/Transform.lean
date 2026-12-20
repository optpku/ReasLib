/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import ReasLib.Analysis.Fourier.NormalizedMatrix

/-!
# One-dimensional discrete Fourier transforms

The normalized cyclic Fourier matrix and its conjugate transpose induce complex-linear
transforms on `Fin n → ℂ`. Their coordinate laws give the negative-phase forward sum
and the positive-phase inverse sum, with coefficient `1 / n` after scaling the
normalized inverse by `1 / √n`.
-/

public section

open scoped Matrix BigOperators

noncomputable section

namespace Matrix

/-- The normalized discrete Fourier transform of nonzero length n is the complex-linear map
induced by the Fourier matrix with negative phase and entry normalization 1 / √n. -/
abbrev normalizedDFT (n : ℕ) [NeZero n] : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  Matrix.mulVecLin (Matrix.normalizedFourier n)

/-- Each coordinate of the normalized discrete Fourier transform is a sum of the
corresponding normalized Fourier matrix entries times the input coordinates. -/
theorem normalizedDFT_apply (n : ℕ) [NeZero n] (f : Fin n → ℂ) (i : Fin n) :
    Matrix.normalizedDFT n f i = ∑ j : Fin n, Matrix.normalizedFourier n i j * f j := by
  simpa [Matrix.normalizedDFT] using Matrix.mulVec_apply_eq_sum (Matrix.normalizedFourier n) f i

/-- The coordinates of the normalized discrete Fourier transform are sums with negative
exponential phase and coefficient 1 / √n for nonzero n. -/
theorem normalizedDFT_apply_exp (n : ℕ) [NeZero n] (f : Fin n → ℂ) (i : Fin n) :
    Matrix.normalizedDFT n f i =
      ∑ j : Fin n,
        (Complex.exp (-Complex.I * 2 * Real.pi / n)) ^ ((i : ℕ) * (j : ℕ)) / Real.sqrt n * f j := by
  -- Rewrite the Fourier-matrix entries using the imported exponential formula for the root.
  simpa [Matrix.normalizedFourier_apply, Matrix.cyclicFourierRoot_eq_exp] using Matrix.normalizedDFT_apply n f i

/-- The normalized inverse discrete Fourier transform of nonzero length n is the
complex-linear map induced by the conjugate transpose of the normalized Fourier matrix. -/
abbrev normalizedInvDFT (n : ℕ) [NeZero n] : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  Matrix.mulVecLin ((Matrix.normalizedFourier n)ᴴ)

/-- Each coordinate of the normalized inverse discrete Fourier transform is the sum of
conjugate-transpose Fourier matrix entries times the input coordinates. -/
theorem normalizedInvDFT_apply (n : ℕ) [NeZero n] (g : Fin n → ℂ) (i : Fin n) :
    Matrix.normalizedInvDFT n g i = ∑ j : Fin n, ((Matrix.normalizedFourier n)ᴴ) i j * g j := by
  simpa [Matrix.normalizedInvDFT] using Matrix.mulVec_apply_eq_sum ((Matrix.normalizedFourier n)ᴴ) g i

/-- Multiplying an adjoint Fourier matrix entry by z and scaling by 1 / √n gives
z times the positive-phase exponential with coefficient 1 / n. -/
private lemma normalizedInvDFTKernel_mul_eq_exp (n : ℕ) [NeZero n] (i j : Fin n) (z : ℂ) :
    ((Real.sqrt n : ℂ)⁻¹) * (((Matrix.normalizedFourier n)ᴴ i j) * z) =
      (n : ℂ)⁻¹ *
        (z * Complex.exp (Complex.I * 2 * Real.pi * (((i : ℕ) * (j : ℕ) : ℂ) / n))) := by
  have hn : (n : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_neZero n).ne'
  have hsqrt : (Real.sqrt n : ℂ) ≠ 0 := by
    simpa using
      (Real.sqrt_ne_zero'.2 (show (0 : ℝ) < n by exact_mod_cast Nat.pos_of_neZero n))
  have hsqrt_sq : ((Real.sqrt n : ℂ) * Real.sqrt n) = n := by
    exact_mod_cast (Real.mul_self_sqrt (show (0 : ℝ) ≤ n by exact_mod_cast Nat.zero_le n))
  have hexp :
      (((i : ℕ) * (j : ℕ) : ℂ)) * (Complex.I * 2 * Real.pi / n) =
        Complex.I * 2 * Real.pi * (((i : ℕ) * (j : ℕ) : ℂ) / n) := by
    field_simp [hn]
  have hstar_exp (x : ℂ) :
      (starRingEnd ℂ) (Complex.exp x) = Complex.exp ((starRingEnd ℂ) x) := by
    exact (Complex.exp_conj (x := x)).symm
  have htwo : ((starRingEnd ℂ) 2 : ℂ) = 2 := by
    change star (2 : ℂ) = 2
    simp
  calc
    ((Real.sqrt n : ℂ)⁻¹) * (((Matrix.normalizedFourier n)ᴴ i j) * z)
      = (((Real.sqrt n : ℂ) * Real.sqrt n)⁻¹) *
          (Complex.exp ((((i : ℕ) * (j : ℕ) : ℂ)) * (Complex.I * 2 * Real.pi / n)) * z) := by
            simp only [conjTranspose_apply, RCLike.star_def]
            rw [Matrix.normalizedFourier_apply, Matrix.cyclicFourierRoot_eq_exp, map_div₀]
            simp only [map_pow]
            rw [hstar_exp]
            simp only [_root_.mul_inv_rev, neg_mul, map_div₀, map_neg, map_mul, Complex.conj_I,
              Complex.conj_ofReal, neg_neg, map_natCast]
            rw [div_eq_mul_inv, ← Complex.exp_nat_mul]
            field_simp [hsqrt]
            simp [htwo, mul_assoc, mul_left_comm, mul_comm]
    _ = (n : ℂ)⁻¹ *
          (Complex.exp ((((i : ℕ) * (j : ℕ) : ℂ)) * (Complex.I * 2 * Real.pi / n)) * z) := by
            rw [hsqrt_sq]
    _ = (n : ℂ)⁻¹ *
          (Complex.exp (Complex.I * 2 * Real.pi * (((i : ℕ) * (j : ℕ) : ℂ) / n)) * z) := by
            rw [hexp]
    _ = (n : ℂ)⁻¹ *
          (z * Complex.exp (Complex.I * 2 * Real.pi * (((i : ℕ) * (j : ℕ) : ℂ) / n))) := by
            simp [mul_left_comm, mul_comm]

/-- Scaling a normalized inverse discrete Fourier transform coordinate by 1 / √n gives
the positive-phase exponential sum with coefficient 1 / n for nonzero n. -/
theorem normalizedInvDFT_apply_exp (n : ℕ) [NeZero n] (g : Fin n → ℂ) (i : Fin n) :
    ((Real.sqrt n : ℂ)⁻¹) * Matrix.normalizedInvDFT n g i =
      (n : ℂ)⁻¹ *
        ∑ j : Fin n, g j *
          Complex.exp (Complex.I * 2 * Real.pi * (((i : ℕ) * (j : ℕ) : ℂ) / n)) := by
  rw [Matrix.normalizedInvDFT_apply]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa [mul_assoc, mul_left_comm, mul_comm] using normalizedInvDFTKernel_mul_eq_exp n i j (g j)

/-- The conjugate transpose of the normalized Fourier matrix times the matrix is the
identity for every nonzero dimension. -/
theorem normalizedFourier_conjTranspose_mul (n : ℕ) [NeZero n] :
    (Matrix.normalizedFourier n)ᴴ * Matrix.normalizedFourier n = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp <| Matrix.normalizedFourier_mem_unitaryGroup n

end Matrix
