/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.UnitaryGroup
public import ReasLib.Analysis.Fourier.NormalizedMatrix
public import ReasLib.LinearAlgebra.Matrix.Vec

/-!
# Discrete Fourier matrices

For positive length `n`, the normalized Fourier matrix has entries given by
powers of `exp(-2πi/n)` scaled by `1 / √n`. It is unitary, so its conjugate
transpose gives the normalized inverse and its action preserves Euclidean inner
products and norms. The unnormalized transform moves the normalization to the
inverse, which has the positive phase and a factor of `1 / n`.

`fourierDiagonalProjection` retains the diagonal in Fourier coordinates and
transforms back. The two-dimensional transforms act on rectangular arrays by
Fourier matrices on the two axes. On vectorized arrays the forward transform is
the Kronecker product of those matrices.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 5.
-/

public section

open scoped Matrix BigOperators Kronecker

noncomputable section

namespace Matrix

/-- The cyclic Fourier root in dimension `n` is an `n`th root of unity. -/
theorem cyclicFourierRoot_pow_card (n : ℕ) [NeZero n] :
    cyclicFourierRoot n ^ n = 1 := by
  rw [cyclicFourierRoot_eq_stdAddChar, ← AddChar.map_nsmul_eq_pow]
  simp [nsmul_eq_mul]

/-- Column `1 : Fin n` of the normalized Fourier matrix is the cyclic Fourier spectrum
scaled by `1 / √n`. -/
theorem normalizedFourier_col_one (n : ℕ) [NeZero n] :
    (normalizedFourier n).col (1 : Fin n) = (1 / Real.sqrt n : ℂ) • cyclicFourierSpectrum n := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
      cases m with
      | zero =>
          funext i
          have hi : i = 0 := Fin.eq_zero i
          subst i
          simp [col_apply, normalizedFourier_apply, cyclicFourierSpectrum_apply]
      | succ k =>
          funext i
          have hone : ((1 : Fin (k + 2)) : ℕ) = 1 :=
            (Fin.val_one' (k + 2)).trans (Nat.mod_eq_of_lt (by omega))
          simp only [col_apply, normalizedFourier_apply, hone, mul_one, Pi.smul_apply,
            smul_eq_mul, cyclicFourierSpectrum_apply, div_eq_mul_inv, one_mul]
          exact mul_comm _ _

/-- The Fourier-diagonal projection of `A` conjugates into the normalized Fourier basis,
discards the off-diagonal entries, and conjugates back to the original coordinates. -/
@[expose] def fourierDiagonalProjection {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (normalizedFourier n)ᴴ * diagonal (((normalizedFourier n) * A * (normalizedFourier n)ᴴ).diag) *
    normalizedFourier n

/-- For the normalized Fourier matrix `F`, the Fourier-diagonal projection is
`Fᴴ * diagonal ((F * A * Fᴴ).diag) * F`. -/
theorem fourierDiagonalProjection_def {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ) :
    fourierDiagonalProjection A =
      (normalizedFourier n)ᴴ * diagonal (((normalizedFourier n) * A * (normalizedFourier n)ᴴ).diag) *
        normalizedFourier n :=
  rfl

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

/-- The unnormalized discrete Fourier transform of nonzero length `n` is the normalized
complex-linear transform scaled by `√n`. -/
@[expose] def unnormalizedDFT (n : ℕ) [NeZero n] : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  (Real.sqrt n : ℂ) • Matrix.normalizedDFT n

/-- As a complex-linear map, the unnormalized DFT is the normalized DFT scaled by `√n`. -/
theorem unnormalizedDFT_def (n : ℕ) [NeZero n] :
    unnormalizedDFT n = (Real.sqrt n : ℂ) • normalizedDFT n :=
  rfl

/-- Each coordinate of the unnormalized transform is `√n` times the corresponding
coordinate of the normalized transform. -/
theorem unnormalizedDFT_apply (n : ℕ) [NeZero n] (f : Fin n → ℂ) (i : Fin n) :
    unnormalizedDFT n f i = (Real.sqrt n : ℂ) * Matrix.normalizedDFT n f i := by
  simp [unnormalizedDFT]

/-- At nonzero length, each coordinate of the unnormalized transform is the sum of the
input coordinates weighted by powers of the negative-phase Fourier root. -/
theorem unnormalizedDFT_apply_sum (n : ℕ) [NeZero n] (f : Fin n → ℂ) (i : Fin n) :
    unnormalizedDFT n f i = ∑ j : Fin n, cyclicFourierRoot n ^ ((i : ℕ) * (j : ℕ)) * f j := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hsqrtR : (Real.sqrt n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (Nat.cast_pos.mpr hn_pos)
  have hsqrtC : (Real.sqrt n : ℂ) ≠ 0 := by
    exact_mod_cast hsqrtR
  -- Cancel the scaling factor against the denominator of each Fourier-matrix entry.
  rw [unnormalizedDFT_apply, normalizedDFT_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [normalizedFourier_apply]
  field_simp [hsqrtC]

/-- The unnormalized DFT sums the input coordinates with negative-phase exponential
weights for each output index of a nonzero finite length. -/
theorem unnormalizedDFT_apply_exp (n : ℕ) [NeZero n] (f : Fin n → ℂ) (i : Fin n) :
    unnormalizedDFT n f i =
      ∑ j : Fin n, f j *
        Complex.exp (-Complex.I * 2 * Real.pi * (((i : ℕ) * (j : ℕ) : ℂ) / n)) := by
  rw [unnormalizedDFT_apply_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cyclicFourierRoot_eq_exp, ← Complex.exp_nat_mul, mul_comm _ (f j)]
  congr 2
  rw [Nat.cast_mul]
  ring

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

/-- The inverse of the unnormalized discrete Fourier transform at nonzero length `n`,
given by the normalized inverse transform scaled by `1 / √n`. -/
@[expose] def inverseDFT (n : ℕ) [NeZero n] : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  ((Real.sqrt n : ℂ)⁻¹) • normalizedInvDFT n

/-- As a complex-linear map, the inverse DFT is the normalized inverse DFT scaled by
`1 / √n`. -/
theorem inverseDFT_def (n : ℕ) [NeZero n] :
    inverseDFT n = ((Real.sqrt n : ℂ)⁻¹) • normalizedInvDFT n :=
  rfl

/-- Each coordinate of the inverse DFT at nonzero length `n` is a positive-phase
exponential sum of the input coordinates divided by `n`. -/
theorem inverseDFT_apply_exp (n : ℕ) [NeZero n] (f : Fin n → ℂ) (i : Fin n) :
    inverseDFT n f i =
      (n : ℂ)⁻¹ *
        ∑ j : Fin n, f j *
          Complex.exp (Complex.I * 2 * Real.pi * (((i : ℕ) * (j : ℕ) : ℂ) / n)) := by
  simpa only [inverseDFT_def, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] using
    normalizedInvDFT_apply_exp n f i

/-- The conjugate transpose of the normalized Fourier matrix times the matrix is the
identity for every nonzero dimension. -/
theorem normalizedFourier_conjTranspose_mul (n : ℕ) [NeZero n] :
    (Matrix.normalizedFourier n)ᴴ * Matrix.normalizedFourier n = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp <| Matrix.normalizedFourier_mem_unitaryGroup n

/-- The normalized Fourier matrix times its conjugate transpose is the identity. -/
theorem normalizedFourier_mul_conjTranspose (n : ℕ) [NeZero n] :
    normalizedFourier n * (normalizedFourier n)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp <| normalizedFourier_mem_unitaryGroup n

/-- Every column of the conjugate transpose of the normalized Fourier matrix is nonzero. -/
theorem normalizedFourier_conjTranspose_col_ne_zero {n : ℕ} [NeZero n] (i : Fin n) :
    ((normalizedFourier n)ᴴ).col i ≠ 0 := by
  have himage :
      normalizedFourier n *ᵥ ((normalizedFourier n)ᴴ).col i = Pi.single i (1 : ℂ) := by
    rw [← mulVec_single_one, mulVec_mulVec, normalizedFourier_mul_conjTranspose, one_mulVec]
  intro hcol
  rw [hcol, mulVec_zero] at himage
  exact (Pi.single_ne_zero_iff.mpr one_ne_zero) himage.symm

/-- The normalized inverse discrete Fourier transform is a right inverse of the normalized
discrete Fourier transform. -/
theorem normalizedDFT_normalizedInvDFT {n : ℕ} [NeZero n] (d : Fin n → ℂ) :
    normalizedDFT n (normalizedInvDFT n d) = d := by
  simpa only [normalizedDFT, normalizedInvDFT, mulVecLin_apply, mulVec_mulVec, one_mulVec] using
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M *ᵥ d)
      (normalizedFourier_mul_conjTranspose n)

/-- In normalized Fourier coordinates, the Fourier-diagonal projection of `A` retains
exactly the diagonal of the conjugated matrix. -/
theorem fourierDiagonalProjection_fourierCoordinates
    {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ) :
    normalizedFourier n * fourierDiagonalProjection A * (normalizedFourier n)ᴴ =
      diagonal ((normalizedFourier n * A * (normalizedFourier n)ᴴ).diag) := by
  rw [fourierDiagonalProjection_def]
  calc
    _ = (normalizedFourier n * (normalizedFourier n)ᴴ) *
        diagonal ((normalizedFourier n * A * (normalizedFourier n)ᴴ).diag) *
        (normalizedFourier n * (normalizedFourier n)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by simp [normalizedFourier_mul_conjTranspose]

/-- For nonzero dimensions `n_y` and `n_x`, the Kronecker product of their normalized
Fourier matrices is unitary on `Fin n_y × Fin n_x`. -/
theorem normalizedFourier_kronecker_mem_unitaryGroup (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] :
    Matrix.normalizedFourier n_y ⊗ₖ Matrix.normalizedFourier n_x ∈
      Matrix.unitaryGroup (Fin n_y × Fin n_x) ℂ := by
  simpa using
    (Matrix.kronecker_mem_unitary
      (Matrix.normalizedFourier_mem_unitaryGroup n_y)
      (Matrix.normalizedFourier_mem_unitaryGroup n_x))

/-- For nonzero dimensions `n_y` and `n_x`, the conjugate transpose of the Kronecker product
of their normalized Fourier matrices times that product is the identity. -/
theorem normalizedFourier_kronecker_conjTranspose_mul (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] :
    (Matrix.normalizedFourier n_y ⊗ₖ Matrix.normalizedFourier n_x)ᴴ *
        (Matrix.normalizedFourier n_y ⊗ₖ Matrix.normalizedFourier n_x) =
      1 :=
  Matrix.mem_unitaryGroup_iff'.mp <| normalizedFourier_kronecker_mem_unitaryGroup n_x n_y

/-- The sum of powers of the cyclic Fourier root over a full period is `n` at zero
frequency and vanishes at every nonzero frequency. -/
theorem cyclicFourierRoot_orthogonality (n : ℕ) [NeZero n] (k : Fin n) :
    ∑ j : Fin n, Matrix.cyclicFourierRoot n ^ ((j : ℕ) * (k : ℕ)) =
      if k = 0 then (n : ℂ) else 0 := by
  classical
  cases n with
  | zero => cases NeZero.ne 0 rfl
  | succ n =>
      let e := (ZMod.finEquiv (n + 1)).toEquiv
      have cast_eq (j : Fin (n + 1)) : ((j : ℕ) : ZMod (n + 1)) = e j := by
        apply Fin.ext
        exact ZMod.val_natCast_of_lt j.is_lt
      have shift_eq_zero : -(e k) = 0 ↔ k = 0 := by
        rw [neg_eq_zero]
        have zero_image : e 0 = 0 := map_zero (ZMod.finEquiv (n + 1))
        rw [← zero_image, e.injective.eq_iff]
      calc
        ∑ j : Fin (n + 1), Matrix.cyclicFourierRoot (n + 1) ^ ((j : ℕ) * (k : ℕ)) =
            ∑ j : Fin (n + 1), ZMod.stdAddChar (e j * -(e k)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.cyclicFourierRoot_eq_stdAddChar, ← AddChar.map_nsmul_eq_pow,
                nsmul_eq_mul, Nat.cast_mul, cast_eq j, cast_eq k]
              simp
        _ = ∑ z : ZMod (n + 1), ZMod.stdAddChar (z * -(e k)) :=
          e.sum_comp (fun z ↦ ZMod.stdAddChar (z * -(e k)))
        _ = if k = 0 then ((n + 1 : ℕ) : ℂ) else 0 := by
          rw [AddChar.sum_mulShift (-(e k)) (ZMod.isPrimitive_stdAddChar (n + 1)),
            ZMod.card]
          by_cases hk : k = 0
          · rw [if_pos hk, if_pos (shift_eq_zero.mpr hk)]
          · rw [if_neg hk, if_neg (mt shift_eq_zero.mp hk), Nat.cast_zero]

/-- At zero frequency, the sum of powers of the cyclic Fourier root over a full
period of nonzero length `n` equals `n`. -/
theorem cyclicFourierRoot_orthogonality_zero (n : ℕ) [NeZero n] :
    ∑ j : Fin n, Matrix.cyclicFourierRoot n ^ ((j : ℕ) * 0) = (n : ℂ) := by
  have h := cyclicFourierRoot_orthogonality n (0 : Fin n)
  rw [if_pos rfl] at h
  simpa only [Fin.val_zero] using h

/-- At a nonzero frequency `k : Fin n`, the sum of powers of the cyclic Fourier root
over a full period of nonzero length `n` vanishes. -/
theorem cyclicFourierRoot_orthogonality_ne_zero (n : ℕ) [NeZero n]
    (k : Fin n) (hk : k ≠ 0) :
    ∑ j : Fin n, Matrix.cyclicFourierRoot n ^ ((j : ℕ) * (k : ℕ)) = 0 := by
  simpa only [if_neg hk] using cyclicFourierRoot_orthogonality n k

/-- The normalized discrete Fourier transform as a continuous linear endomorphism of
`EuclideanSpace ℂ (Fin n)`. -/
@[expose] def normalizedFourierCLM (n : ℕ) [NeZero n] :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (Matrix.normalizedFourier n)

/-- The underlying linear map of the continuous Fourier transform is the Euclidean
linear map of the normalized Fourier matrix. -/
@[simp] theorem normalizedFourierCLM_toLinearMap (n : ℕ) [NeZero n] :
    (Matrix.normalizedFourierCLM n).toLinearMap =
      Matrix.toEuclideanLin (Matrix.normalizedFourier n) :=
  rfl

/-- Applying the continuous Fourier transform agrees with applying the Euclidean
linear map of the normalized Fourier matrix. -/
@[simp] theorem normalizedFourierCLM_apply (n : ℕ) [NeZero n]
    (x : EuclideanSpace ℂ (Fin n)) :
    Matrix.normalizedFourierCLM n x = Matrix.toEuclideanLin (Matrix.normalizedFourier n) x :=
  rfl

/-- The continuous Euclidean endomorphism induced by the normalized Fourier matrix is unitary. -/
theorem normalizedFourierCLM_mem_unitary (n : ℕ) [NeZero n] :
    Matrix.normalizedFourierCLM n ∈
      unitary (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
  simpa only [Matrix.normalizedFourierCLM] using
    Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
      (Matrix.normalizedFourier_mem_unitaryGroup n)

/-- The linear action of the normalized Fourier matrix preserves the complex Euclidean inner
product. -/
theorem normalizedFourier_inner_preserving (n : ℕ) [NeZero n]
    (x y : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (Matrix.toEuclideanLin (Matrix.normalizedFourier n) x)
      (Matrix.toEuclideanLin (Matrix.normalizedFourier n) y) = inner ℂ x y := by
  simpa only [Matrix.normalizedFourierCLM_apply] using
    ContinuousLinearMap.inner_map_map_of_mem_unitary (Matrix.normalizedFourierCLM_mem_unitary n) x y

/-- The linear action of the normalized Fourier matrix preserves the Euclidean norm. -/
theorem normalizedFourier_norm_preserving (n : ℕ) [NeZero n]
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanLin (Matrix.normalizedFourier n) x‖ = ‖x‖ := by
  simpa only [Matrix.normalizedFourierCLM_apply] using
    ContinuousLinearMap.norm_map_of_mem_unitary (Matrix.normalizedFourierCLM_mem_unitary n) x

/-- The normalized discrete Fourier transform preserves the inner product of every pair of
complex Euclidean vectors and the norm of every such vector. -/
theorem normalizedFourier_inner_norm_preserving (n : ℕ) [NeZero n] :
    (∀ x y : EuclideanSpace ℂ (Fin n),
      inner ℂ (Matrix.toEuclideanLin (Matrix.normalizedFourier n) x)
        (Matrix.toEuclideanLin (Matrix.normalizedFourier n) y) = inner ℂ x y) ∧
    (∀ x : EuclideanSpace ℂ (Fin n),
      ‖Matrix.toEuclideanLin (Matrix.normalizedFourier n) x‖ = ‖x‖) :=
  ⟨Matrix.normalizedFourier_inner_preserving n, Matrix.normalizedFourier_norm_preserving n⟩

/-- The normalized two-dimensional discrete Fourier transform on
`Matrix (Fin n_x) (Fin n_y) ℂ` as a `ℂ`-linear map. -/
abbrev dft2D (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] :
    Matrix (Fin n_x) (Fin n_y) ℂ →ₗ[ℂ] Matrix (Fin n_x) (Fin n_y) ℂ :=
  (mulLeftLinearMap (Fin n_y) ℂ (Matrix.normalizedFourier n_x)).comp
    (mulRightLinearMap (Fin n_x) ℂ ((Matrix.normalizedFourier n_y)ᵀ))

/-- The forward two-dimensional Fourier transform is left multiplication by
`Matrix.normalizedFourier n_x` and right multiplication by `(Matrix.normalizedFourier n_y)ᵀ`. -/
theorem dft2D_def (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (f : Matrix (Fin n_x) (Fin n_y) ℂ) :
    Matrix.dft2D n_x n_y f =
      Matrix.normalizedFourier n_x * f * (Matrix.normalizedFourier n_y)ᵀ := by
  -- Expand the linear map and reassociate the matrix product.
  simp [Matrix.dft2D, Matrix.mul_assoc]

/-- Column-stacking the normalized two-dimensional Fourier transform of a complex matrix
with nonzero rectangular dimensions turns the two-sided Fourier-matrix action into the
Kronecker product of the column and row Fourier matrices acting on `f.vec`. -/
theorem vec_dft2D (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (f : Matrix (Fin n_x) (Fin n_y) ℂ) :
    (dft2D n_x n_y f).vec = (normalizedFourier n_y ⊗ₖ normalizedFourier n_x) *ᵥ f.vec := by
  rw [dft2D_def, ← kronecker_mulVec_vec]

/-- On a complex matrix with nonzero rectangular dimensions, the normalized two-dimensional
Fourier transform is reconstructed by `Matrix.of` from the Kronecker product of the column
and row Fourier matrices applied to `f.vec`, with entry `(i, j)` read at index `(j, i)`. -/
theorem dft2D_eq_of_kronecker_mulVec (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (f : Matrix (Fin n_x) (Fin n_y) ℂ) :
    dft2D n_x n_y f =
      Matrix.of (fun i j ↦ ((normalizedFourier n_y ⊗ₖ normalizedFourier n_x) *ᵥ f.vec) (j, i)) := by
  calc
    dft2D n_x n_y f = Matrix.of (fun i j ↦ (dft2D n_x n_y f).vec (j, i)) :=
      (of_vec (dft2D n_x n_y f)).symm
    _ = _ := congrArg (fun v : Fin n_y × Fin n_x → ℂ ↦ Matrix.of (fun i j ↦ v (j, i)))
      (vec_dft2D n_x n_y f)

/-- Each entry of the forward two-dimensional discrete Fourier transform on a complex
matrix with nonzero rectangular dimensions is a double sum against the normalized
one-dimensional Fourier kernels for the two coordinates. -/
theorem dft2D_apply (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (f : Matrix (Fin n_x) (Fin n_y) ℂ) (i : Fin n_x) (j : Fin n_y) :
    Matrix.dft2D n_x n_y f i j =
      ∑ i' : Fin n_x, ∑ j' : Fin n_y,
        Matrix.normalizedFourier n_x i i' * f i' j' * Matrix.normalizedFourier n_y j j' := by
  rw [dft2D_def]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- Scaling the product of two normalized Fourier matrix entries and a scalar by
the product of the square roots of the dimensions gives the scalar times the
negative-phase exponential. -/
private lemma dft2DKernel_mul_eq_exp (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (i i' : Fin n_x) (j j' : Fin n_y) (z : ℂ) :
    ((Real.sqrt n_x : ℂ) * Real.sqrt n_y) *
        (Matrix.normalizedFourier n_x i i' * z * Matrix.normalizedFourier n_y j j') =
      z *
        Complex.exp
          (-Complex.I * 2 * Real.pi *
            ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) +
              (((j : ℕ) * (j' : ℕ) : ℂ) / n_y))) := by
  have hsx : (Real.sqrt n_x : ℂ) ≠ 0 := by
    simpa using
      (Real.sqrt_ne_zero'.2 (show (0 : ℝ) < n_x by exact_mod_cast Nat.pos_of_neZero n_x))
  have hsy : (Real.sqrt n_y : ℂ) ≠ 0 := by
    simpa using
      (Real.sqrt_ne_zero'.2 (show (0 : ℝ) < n_y by exact_mod_cast Nat.pos_of_neZero n_y))
  have hexp :
      ((i : ℕ) * (i' : ℕ) : ℂ) * (-Complex.I * 2 * Real.pi / n_x) +
          ((j : ℕ) * (j' : ℕ) : ℂ) * (-Complex.I * 2 * Real.pi / n_y) =
        -Complex.I * 2 * Real.pi *
          ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) + (((j : ℕ) * (j' : ℕ) : ℂ) / n_y)) := by
    rw [mul_add]
    ring
  have hphase :
      Complex.exp (((i : ℕ) * (i' : ℕ) : ℂ) * (-Complex.I * 2 * Real.pi / n_x)) *
          Complex.exp (((j : ℕ) * (j' : ℕ) : ℂ) * (-Complex.I * 2 * Real.pi / n_y)) =
        Complex.exp
          (-Complex.I * 2 * Real.pi *
            ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) + (((j : ℕ) * (j' : ℕ) : ℂ) / n_y))) := by
    rw [← Complex.exp_add, hexp]
  calc
    ((Real.sqrt n_x : ℂ) * Real.sqrt n_y) *
        (Matrix.normalizedFourier n_x i i' * z * Matrix.normalizedFourier n_y j j')
      =
        z *
          (Complex.exp (((i : ℕ) * (i' : ℕ) : ℂ) * (-Complex.I * 2 * Real.pi / n_x)) *
            Complex.exp (((j : ℕ) * (j' : ℕ) : ℂ) * (-Complex.I * 2 * Real.pi / n_y))) := by
          simp only [Matrix.normalizedFourier_apply, Matrix.cyclicFourierRoot_eq_exp,
            ← Complex.exp_nat_mul, Nat.cast_mul]
          field_simp [hsx, hsy]
    _ =
        z *
          Complex.exp
            (-Complex.I * 2 * Real.pi *
              ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) + (((j : ℕ) * (j' : ℕ) : ℂ) / n_y))) := by
          exact congrArg (fun w : ℂ => z * w) hphase

/-- The normalized forward two-dimensional Fourier transform has a scaled
double-sum exponential coordinate formula after expanding the normalized
Fourier-matrix kernels. -/
theorem dft2D_apply_exp (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (f : Matrix (Fin n_x) (Fin n_y) ℂ) (i : Fin n_x) (j : Fin n_y) :
    ((Real.sqrt n_x : ℂ) * Real.sqrt n_y) * Matrix.dft2D n_x n_y f i j =
      ∑ i' : Fin n_x, ∑ j' : Fin n_y,
        f i' j' *
          Complex.exp
            (-Complex.I * 2 * Real.pi *
              ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) +
                (((j : ℕ) * (j' : ℕ) : ℂ) / n_y))) := by
  -- Expand the two-sided matrix product into a double sum.
  rw [dft2D_apply n_x n_y f i j]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  -- Each summand is exactly the normalized forward kernel with negative phase.
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    dft2DKernel_mul_eq_exp n_x n_y i i' j j' (f i' j')

/-- The inverse normalized two-dimensional discrete Fourier transform on
`Matrix (Fin n_x) (Fin n_y) ℂ` as a `ℂ`-linear map. -/
abbrev invDFT2D (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] :
    Matrix (Fin n_x) (Fin n_y) ℂ →ₗ[ℂ] Matrix (Fin n_x) (Fin n_y) ℂ :=
  (mulLeftLinearMap (Fin n_y) ℂ ((Matrix.normalizedFourier n_x)ᴴ)).comp
    (mulRightLinearMap (Fin n_x) ℂ (((Matrix.normalizedFourier n_y)ᴴ)ᵀ))

/-- The inverse two-dimensional Fourier transform is left multiplication by
`(Matrix.normalizedFourier n_x)ᴴ` and right multiplication by `((Matrix.normalizedFourier n_y)ᴴ)ᵀ`. -/
theorem invDFT2D_def (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (g : Matrix (Fin n_x) (Fin n_y) ℂ) :
    Matrix.invDFT2D n_x n_y g =
      (Matrix.normalizedFourier n_x)ᴴ * g * ((Matrix.normalizedFourier n_y)ᴴ)ᵀ := by
  -- Expand the linear map and reassociate the matrix product.
  simp [Matrix.invDFT2D, Matrix.mul_assoc]

/-- Each entry of the inverse two-dimensional discrete Fourier transform on a complex
matrix with nonzero rectangular dimensions is a double sum against the adjoints of the
normalized one-dimensional Fourier matrices for the two coordinates. -/
theorem invDFT2D_apply (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (g : Matrix (Fin n_x) (Fin n_y) ℂ) (i : Fin n_x) (j : Fin n_y) :
    Matrix.invDFT2D n_x n_y g i j =
      ∑ i' : Fin n_x, ∑ j' : Fin n_y,
        ((Matrix.normalizedFourier n_x)ᴴ) i i' * g i' j' * ((Matrix.normalizedFourier n_y)ᴴ) j j' := by
  rw [invDFT2D_def]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- Scaling the product of two adjoint Fourier matrix entries and a scalar by
the reciprocal of the product of the square roots of the dimensions gives the
scalar times the positive-phase exponential divided by the product of the dimensions. -/
private lemma invDFT2DKernel_mul_eq_exp (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (i i' : Fin n_x) (j j' : Fin n_y) (z : ℂ) :
    (((Real.sqrt n_x : ℂ) * Real.sqrt n_y)⁻¹) *
        (((Matrix.normalizedFourier n_x)ᴴ i i') * z * ((Matrix.normalizedFourier n_y)ᴴ j j')) =
      (n_x * n_y : ℂ)⁻¹ *
        (z *
          Complex.exp
            (Complex.I * 2 * Real.pi *
              ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) +
                (((j : ℕ) * (j' : ℕ) : ℂ) / n_y)))) := by
  have hx := normalizedInvDFTKernel_mul_eq_exp n_x i i' z
  have hy := normalizedInvDFTKernel_mul_eq_exp n_y j j' 1
  simp only [mul_one, one_mul] at hy
  calc
    (((Real.sqrt n_x : ℂ) * Real.sqrt n_y)⁻¹) *
        (((Matrix.normalizedFourier n_x)ᴴ i i') * z * ((Matrix.normalizedFourier n_y)ᴴ j j'))
      = (((Real.sqrt n_x : ℂ)⁻¹) * (((Matrix.normalizedFourier n_x)ᴴ i i') * z)) *
          (((Real.sqrt n_y : ℂ)⁻¹) * ((Matrix.normalizedFourier n_y)ᴴ j j')) := by
            rw [_root_.mul_inv_rev]
            ring
    _ = (n_x * n_y : ℂ)⁻¹ *
          (z *
            (Complex.exp (Complex.I * 2 * Real.pi * (((i : ℕ) * (i' : ℕ) : ℂ) / n_x)) *
              Complex.exp (Complex.I * 2 * Real.pi * (((j : ℕ) * (j' : ℕ) : ℂ) / n_y)))) := by
            rw [hx, hy, _root_.mul_inv_rev]
            ring
    _ = _ := by rw [← Complex.exp_add, ← mul_add]

/-- The normalized inverse two-dimensional Fourier transform has a scaled
double-sum exponential coordinate formula after expanding the conjugated
Fourier-matrix kernels. -/
theorem invDFT2D_apply_exp (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (g : Matrix (Fin n_x) (Fin n_y) ℂ) (i : Fin n_x) (j : Fin n_y) :
    (((Real.sqrt n_x : ℂ) * Real.sqrt n_y)⁻¹) * Matrix.invDFT2D n_x n_y g i j =
      (n_x * n_y : ℂ)⁻¹ *
        ∑ i' : Fin n_x, ∑ j' : Fin n_y,
          g i' j' *
            Complex.exp
              (Complex.I * 2 * Real.pi *
                ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) +
                  (((j : ℕ) * (j' : ℕ) : ℂ) / n_y))) := by
  -- Expand the two-sided matrix product into a double sum.
  rw [invDFT2D_apply n_x n_y g i j]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  -- Each summand is exactly the normalized inverse kernel with positive phase.
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    invDFT2DKernel_mul_eq_exp n_x n_y i i' j j' (g i' j')

end Matrix
