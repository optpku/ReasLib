/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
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
public import ReasLib.Analysis.Fourier.Transform
public import ReasLib.LinearAlgebra.Matrix.Vec

/-!
# Discrete Fourier matrices

For positive length `n`, the normalized Fourier matrix has entries given by
powers of `exp(-2πi/n)` scaled by `1 / √n`. It is unitary, so its conjugate
transpose gives the normalized inverse and its action preserves Euclidean inner
products and norms. The unnormalized transform moves the normalization to the
inverse, which has the positive phase and a factor of `1 / n`.

The Fourier-coordinate law describes the diagonal retained by
`fourierDiagonalProjection`. The two-dimensional transforms act on rectangular arrays by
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
          · rw [ite_eq_left hk, ite_eq_left (shift_eq_zero.mpr hk)]
          · rw [ite_eq_right hk, ite_eq_right (mt shift_eq_zero.mp hk), Nat.cast_zero]

/-- At zero frequency, the sum of powers of the cyclic Fourier root over a full
period of nonzero length `n` equals `n`. -/
theorem cyclicFourierRoot_orthogonality_zero (n : ℕ) [NeZero n] :
    ∑ j : Fin n, Matrix.cyclicFourierRoot n ^ ((j : ℕ) * 0) = (n : ℂ) := by
  have h := cyclicFourierRoot_orthogonality n (0 : Fin n)
  rw [ite_eq_left rfl] at h
  simpa only [Fin.val_zero] using h

/-- At a nonzero frequency `k : Fin n`, the sum of powers of the cyclic Fourier root
over a full period of nonzero length `n` vanishes. -/
theorem cyclicFourierRoot_orthogonality_ne_zero (n : ℕ) [NeZero n]
    (k : Fin n) (hk : k ≠ 0) :
    ∑ j : Fin n, Matrix.cyclicFourierRoot n ^ ((j : ℕ) * (k : ℕ)) = 0 := by
  simpa only [ite_eq_right hk] using cyclicFourierRoot_orthogonality n k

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
  -- Specialize the one-dimensional formula to an input supported at a single index.
  have kernel (n : ℕ) [NeZero n] (a b : Fin n) (w : ℂ) :
      (Real.sqrt n : ℂ)⁻¹ * ((Matrix.normalizedFourier n)ᴴ a b * w) =
        (n : ℂ)⁻¹ * (w * Complex.exp (Complex.I * 2 * Real.pi * (((a : ℕ) * (b : ℕ) : ℂ) / n))) := by
    simpa [normalizedInvDFT_apply, Pi.single_apply, mul_ite, ite_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq'] using
      normalizedInvDFT_apply_exp n (Pi.single b w) a
  have hx := kernel n_x i i' z
  have hy := kernel n_y j j' 1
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

/-- The unnormalized two-dimensional DFT scales the normalized transform by
the product of the square roots of the two dimensions. -/
@[expose] def unnormalizedDFT2D (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] :
    Matrix (Fin n_x) (Fin n_y) ℂ → Matrix (Fin n_x) (Fin n_y) ℂ :=
  fun f ↦
    ((Real.sqrt n_x : ℂ) * Real.sqrt n_y) •
      Matrix.dft2D n_x n_y f

/-- The unnormalized two-dimensional DFT is the scaled two-sided action
of the normalized Fourier matrices. -/
theorem unnormalizedDFT2D_def (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (f : Matrix (Fin n_x) (Fin n_y) ℂ) :
    Matrix.unnormalizedDFT2D n_x n_y f =
      ((Real.sqrt n_x : ℂ) * Real.sqrt n_y) •
        (Matrix.normalizedFourier n_x * f * (Matrix.normalizedFourier n_y)ᵀ) := by
  rw [Matrix.unnormalizedDFT2D, Matrix.dft2D_def]

/-- Each entry of the unnormalized two-dimensional DFT is a double sum
with the negative-phase exponential kernel. -/
theorem unnormalizedDFT2D_apply_exp (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (f : Matrix (Fin n_x) (Fin n_y) ℂ) (i : Fin n_x) (j : Fin n_y) :
    Matrix.unnormalizedDFT2D n_x n_y f i j =
      ∑ i' : Fin n_x, ∑ j' : Fin n_y,
        f i' j' *
          Complex.exp
            (-Complex.I * 2 * Real.pi *
              ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) +
                (((j : ℕ) * (j' : ℕ) : ℂ) / n_y))) := by
  simpa [Matrix.unnormalizedDFT2D] using Matrix.dft2D_apply_exp n_x n_y f i j

/-- The inverse two-dimensional DFT scales the normalized inverse
transform by the reciprocal product of the square roots of the dimensions. -/
@[expose] def inverseDFT2D (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] :
    Matrix (Fin n_x) (Fin n_y) ℂ → Matrix (Fin n_x) (Fin n_y) ℂ :=
  fun g ↦
    (((Real.sqrt n_x : ℂ) * Real.sqrt n_y)⁻¹) •
      Matrix.invDFT2D n_x n_y g

/-- The inverse two-dimensional DFT is the scaled two-sided action of the
adjoint Fourier matrices, with the right factor transposed. -/
theorem inverseDFT2D_def (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (g : Matrix (Fin n_x) (Fin n_y) ℂ) :
    Matrix.inverseDFT2D n_x n_y g =
      (((Real.sqrt n_x : ℂ) * Real.sqrt n_y)⁻¹) •
        ((Matrix.normalizedFourier n_x)ᴴ * g * ((Matrix.normalizedFourier n_y)ᴴ)ᵀ) := by
  rw [Matrix.inverseDFT2D, Matrix.invDFT2D_def]

/-- Each entry of the inverse two-dimensional DFT is a double sum
with the positive-phase exponential kernel and reciprocal area factor. -/
theorem inverseDFT2D_apply_exp (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (g : Matrix (Fin n_x) (Fin n_y) ℂ) (i : Fin n_x) (j : Fin n_y) :
    Matrix.inverseDFT2D n_x n_y g i j =
      (n_x * n_y : ℂ)⁻¹ *
        ∑ i' : Fin n_x, ∑ j' : Fin n_y,
          g i' j' *
            Complex.exp
              (Complex.I * 2 * Real.pi *
                ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) +
                  (((j : ℕ) * (j' : ℕ) : ℂ) / n_y))) := by
  simpa [Matrix.inverseDFT2D] using Matrix.invDFT2D_apply_exp n_x n_y g i j

/-- Column-stacking the unnormalized two-dimensional DFT gives the action of
the scaled Kronecker product of the column and row Fourier matrices. -/
theorem vec_unnormalizedDFT2D (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (f : Matrix (Fin n_x) (Fin n_y) ℂ) :
    Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y f) =
      (((Real.sqrt n_x : ℂ) * Real.sqrt n_y) •
        ((Matrix.normalizedFourier n_y) ⊗ₖ (Matrix.normalizedFourier n_x))) *ᵥ Matrix.vec f := by
  rw [unnormalizedDFT2D, Matrix.vec_smul, vec_dft2D, smul_mulVec]

/-- Column-stacking the inverse two-dimensional DFT gives the action of the
scaled Kronecker product of the adjoint column and row Fourier matrices. -/
theorem vec_inverseDFT2D (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (g : Matrix (Fin n_x) (Fin n_y) ℂ) :
    Matrix.vec (Matrix.inverseDFT2D n_x n_y g) =
      ((((Real.sqrt n_x : ℂ) * Real.sqrt n_y)⁻¹) •
        (((Matrix.normalizedFourier n_y)ᴴ) ⊗ₖ ((Matrix.normalizedFourier n_x)ᴴ))) *ᵥ Matrix.vec g := by
  rw [inverseDFT2D_def, Matrix.vec_smul, ← Matrix.kronecker_mulVec_vec, smul_mulVec]

/-- The negative-phase two-dimensional Fourier kernel factors into powers
of the two cyclic Fourier spectra. -/
private theorem exp_eq_prod_cyclicFourierSpectra
    (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (i i' : Fin n_x) (j j' : Fin n_y) :
    Complex.exp
      (-Complex.I * 2 * Real.pi *
        ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) + (((j : ℕ) * (j' : ℕ) : ℂ) / n_y))) =
      Matrix.cyclicFourierSpectrum n_y j ^ (j' : ℕ) *
        Matrix.cyclicFourierSpectrum n_x i ^ (i' : ℕ) := by
  have hnx : (n_x : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_neZero n_x).ne'
  have hny : (n_y : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_neZero n_y).ne'
  have hx :
      Matrix.cyclicFourierSpectrum n_x i ^ (i' : ℕ) =
        Complex.exp (((i : ℕ) * (i' : ℕ) : ℂ) * (-Complex.I * 2 * Real.pi / n_x)) := by
    rw [Matrix.cyclicFourierSpectrum_apply, ← pow_mul, Matrix.cyclicFourierRoot_eq_exp, ← Complex.exp_nat_mul]
    congr 1
    field_simp [hnx]
    norm_num [Nat.cast_mul]
  have hy :
      Matrix.cyclicFourierSpectrum n_y j ^ (j' : ℕ) =
        Complex.exp (((j : ℕ) * (j' : ℕ) : ℂ) * (-Complex.I * 2 * Real.pi / n_y)) := by
    rw [Matrix.cyclicFourierSpectrum_apply, ← pow_mul, Matrix.cyclicFourierRoot_eq_exp, ← Complex.exp_nat_mul]
    congr 1
    field_simp [hny]
    norm_num [Nat.cast_mul]
  have hphase :
      (((j : ℕ) * (j' : ℕ) : ℂ) * (-Complex.I * 2 * Real.pi / n_y)) +
          (((i : ℕ) * (i' : ℕ) : ℂ) * (-Complex.I * 2 * Real.pi / n_x)) =
        -Complex.I * 2 * Real.pi *
          ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) + (((j : ℕ) * (j' : ℕ) : ℂ) / n_y)) := by
    field_simp [hnx, hny]
    ring
  calc
    Complex.exp
        (-Complex.I * 2 * Real.pi *
          ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) + (((j : ℕ) * (j' : ℕ) : ℂ) / n_y)))
      = Complex.exp
          ((((j : ℕ) * (j' : ℕ) : ℂ) * (-Complex.I * 2 * Real.pi / n_y)) +
            (((i : ℕ) * (i' : ℕ) : ℂ) * (-Complex.I * 2 * Real.pi / n_x))) := by
              congr 1
              exact hphase.symm
    _ =
        Complex.exp (((j : ℕ) * (j' : ℕ) : ℂ) * (-Complex.I * 2 * Real.pi / n_y)) *
          Complex.exp (((i : ℕ) * (i' : ℕ) : ℂ) * (-Complex.I * 2 * Real.pi / n_x)) := by
            rw [Complex.exp_add]
    _ = Matrix.cyclicFourierSpectrum n_y j ^ (j' : ℕ) *
          Matrix.cyclicFourierSpectrum n_x i ^ (i' : ℕ) := by
            rw [← hy, ← hx]

/-- A column-stacked unnormalized two-dimensional DFT coefficient is the
sum against the product of the cyclic Fourier spectra for the two axes. -/
theorem vec_unnormalizedDFT2D_apply_sum
    (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y] (t : Matrix (Fin n_x) (Fin n_y) ℂ)
    (q : Fin n_y × Fin n_x) :
    Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t) q =
      ∑ p : Fin n_y × Fin n_x,
        t p.2 p.1 *
          (Matrix.cyclicFourierSpectrum n_y q.1 ^ (p.1 : ℕ) *
            Matrix.cyclicFourierSpectrum n_x q.2 ^ (p.2 : ℕ)) := by
  rcases q with ⟨j, i⟩
  calc
    Matrix.vec (Matrix.unnormalizedDFT2D n_x n_y t) (j, i)
      = ∑ i' : Fin n_x, ∑ j' : Fin n_y,
          t i' j' *
            Complex.exp
              (-Complex.I * 2 * Real.pi *
                ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) +
                  (((j : ℕ) * (j' : ℕ) : ℂ) / n_y))) := by
                    simpa [Matrix.vec] using Matrix.unnormalizedDFT2D_apply_exp n_x n_y t i j
    _ = ∑ j' : Fin n_y, ∑ i' : Fin n_x,
          t i' j' *
            Complex.exp
              (-Complex.I * 2 * Real.pi *
                ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) +
                  (((j : ℕ) * (j' : ℕ) : ℂ) / n_y))) := by
                    rw [Finset.sum_comm]
    _ = ∑ p : Fin n_y × Fin n_x,
          t p.2 p.1 *
            Complex.exp
              (-Complex.I * 2 * Real.pi *
                ((((i : ℕ) * (p.2 : ℕ) : ℂ) / n_x) +
                  (((j : ℕ) * (p.1 : ℕ) : ℂ) / n_y))) := by
                    rw [← Fintype.sum_prod_type']
    _ = ∑ p : Fin n_y × Fin n_x,
          t p.2 p.1 *
            (Matrix.cyclicFourierSpectrum n_y j ^ (p.1 : ℕ) *
              Matrix.cyclicFourierSpectrum n_x i ^ (p.2 : ℕ)) := by
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                rcases p with ⟨j', i'⟩
                rw [exp_eq_prod_cyclicFourierSpectra]

end Matrix
