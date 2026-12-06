/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.Fourier.Circulant
public import ReasLib.Analysis.Matrix.CirculantApproximation.Basic
public import ReasLib.Analysis.Matrix.CirculantFrobenius
public import ReasLib.Analysis.Matrix.Frobenius
public import ReasLib.LinearAlgebra.Matrix.Toeplitz

/-!
# Best circulant approximation in Frobenius norm

A best complex circulant approximation is obtained by changing to the
normalized Fourier basis, retaining the diagonal, and changing back.
For real matrices, the projection can also be computed by averaging
entries along each cyclic diagonal. On a Toeplitz matrix, each coefficient
is a weighted average of the two ordinary diagonals that wrap to that
cyclic diagonal.

The real projection fixes circulant matrices, preserves symmetry and
positive definiteness, and minimizes the Frobenius error even when the
competitors are complex circulant matrices.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 5.
-/

public section

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace Matrix

/-- Conjugating an arbitrary diagonal matrix back from the normalized Fourier basis
produces a circulant matrix. -/
lemma fourierDiagonalForm_mem_circulantMatrices
    {n : ℕ} [NeZero n] (d : Fin n → ℂ) :
    ((normalizedFourier n)ᴴ * diagonal d * normalizedFourier n) ∈ circulantMatrices n := by
  -- Use the scaled inverse Fourier coefficients as the circulant generator.
  rw [mem_circulantMatrices_iff]
  refine ⟨(1 / Real.sqrt n : ℂ) • Matrix.normalizedInvDFT n d, ?_⟩
  have hdiag := Matrix.smul_circulant_eq_normalizedFourier_diagonal n (Matrix.normalizedInvDFT n d)
  rw [normalizedDFT_normalizedInvDFT] at hdiag
  rw [← Matrix.circulant_smul] at hdiag
  exact hdiag

/-- Every complex circulant matrix is diagonal in the normalized Fourier basis. -/
lemma exists_fourierDiagonalForm_of_mem_circulantMatrices
    {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℂ} :
    M ∈ circulantMatrices n →
      ∃ d : Fin n → ℂ, M = (normalizedFourier n)ᴴ * diagonal d * normalizedFourier n := by
  intro hM
  rw [mem_circulantMatrices_iff] at hM
  rcases hM with ⟨c, rfl⟩
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_neZero n
  have hsqrt_ne : (Real.sqrt n : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.2 hn_pos
  refine ⟨(Real.sqrt n : ℂ) • Matrix.normalizedDFT n c, ?_⟩
  -- Rescale the normalized diagonalization to recover the unscaled circulant matrix.
  calc
    Matrix.circulant c = (Real.sqrt n : ℂ) • ((1 / Real.sqrt n : ℂ) • Matrix.circulant c) := by
      rw [one_div, smul_smul, mul_inv_cancel₀ hsqrt_ne, one_smul]
    _ = (Real.sqrt n : ℂ) •
          ((normalizedFourier n)ᴴ * diagonal (normalizedDFT n c) * normalizedFourier n) := by
      rw [Matrix.smul_circulant_eq_normalizedFourier_diagonal]
    _ = (normalizedFourier n)ᴴ * diagonal ((Real.sqrt n : ℂ) • Matrix.normalizedDFT n c) *
          normalizedFourier n := by
      simp [Matrix.diagonal_smul, Matrix.mul_assoc]

/-- Every best circulant approximation of `A` in Frobenius norm equals the Fourier-diagonal
projection of `A`, obtained by keeping just the diagonal in the normalized Fourier basis. -/
theorem bestCirculantApproximation_eq_fourierDiagonalProjection
    {n : ℕ} [NeZero n] (A C : Matrix (Fin n) (Fin n) ℂ)
    (hC : IsBestCirculantApproximation A C) :
    C = fourierDiagonalProjection A := by
  let X : Matrix (Fin n) (Fin n) ℂ := (normalizedFourier n) * A * (normalizedFourier n)ᴴ
  rcases exists_fourierDiagonalForm_of_mem_circulantMatrices hC.mem_admissible with ⟨d, hCd⟩
  have hProjection_mem : fourierDiagonalProjection A ∈ circulantMatrices n := by
    -- The Fourier-diagonal truncation is circulant because every Fourier-diagonal matrix is.
    rw [fourierDiagonalProjection_def]
    exact fourierDiagonalForm_mem_circulantMatrices X.diag
  have hOptimal :
      ‖A - ((normalizedFourier n)ᴴ * diagonal d * normalizedFourier n)‖ ≤
        ‖A - fourierDiagonalProjection A‖ := by
    -- Evaluate the minimizer certificate at the Fourier-diagonal truncation candidate.
    have hmin := (isMinOn_iff.mp hC.optimal) (fourierDiagonalProjection A) hProjection_mem
    simpa [circulantApproximationObjective_def, hCd, norm_sub_rev] using hmin
  have hDiag_le : ‖X - diagonal d‖ ≤ ‖X - diagonal X.diag‖ := by
    -- Transport the circulant optimization problem into Fourier coordinates,
    -- where it becomes the nearest-diagonal problem.
    calc
      ‖X - diagonal d‖
          = ‖A - ((normalizedFourier n)ᴴ * diagonal d * normalizedFourier n)‖ := by
              simpa [X] using (frobenius_norm_sub_unitaryConj_eq
                (normalizedFourier_mem_unitaryGroup n) A (diagonal d)).symm
      _ ≤ ‖A - fourierDiagonalProjection A‖ := hOptimal
      _ = ‖X - diagonal X.diag‖ := by
            simpa [X, fourierDiagonalProjection_def] using
              frobenius_norm_sub_unitaryConj_eq
                (normalizedFourier_mem_unitaryGroup n) A (diagonal X.diag)
  have hd : d = X.diag := eq_diag_of_frobenius_norm_sub_diagonal_le X hDiag_le
  -- Substitute the minimizing diagonal back into the extracted Fourier-diagonal form of `C`.
  simp [X, fourierDiagonalProjection_def, hCd, hd]

/-- The generating coefficients of the circulant approximation of a real square matrix,
indexed by `j : Fin n`. -/
@[expose]
def circulantFrobeniusCoeffs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  fun j ↦ (1 / (n : ℝ)) * inner ℝ A (Matrix.circulantRightShift n ^ (j : ℕ))

/-- Each generating coefficient is the real Frobenius pairing with the corresponding
right-shift power, divided by the matrix dimension. -/
@[simp] theorem circulantFrobeniusCoeffs_apply
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    circulantFrobeniusCoeffs A j =
      (1 / (n : ℝ)) * inner ℝ A (Matrix.circulantRightShift n ^ (j : ℕ)) := rfl

/-- The circulant approximation of a real square matrix generated by its normalized
Frobenius pairings with the powers of the right shift. -/
@[expose]
def circulantFrobeniusApproximation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.circulant (circulantFrobeniusCoeffs A)

/-- `Matrix.circulantFrobeniusApproximation A` is the circulant matrix generated by
`Matrix.circulantFrobeniusCoeffs A`. -/
theorem circulantFrobeniusApproximation_eq_circulant_coeffs
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    circulantFrobeniusApproximation A = Matrix.circulant (circulantFrobeniusCoeffs A) := rfl

/-- The Frobenius approximation of a real square matrix `A` belongs to the real
circulant submodule, with generating vector `circulantFrobeniusCoeffs A`. -/
theorem circulantFrobeniusApproximation_mem_circulantSubmodule
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    circulantFrobeniusApproximation A ∈ circulantSubmodule ℝ n :=
  mem_circulantSubmodule_iff.mpr
    ⟨circulantFrobeniusCoeffs A, (circulantFrobeniusApproximation_eq_circulant_coeffs A).symm⟩

/-- The real Frobenius circulant approximation as a linear endomorphism of square matrices. -/
@[expose] def circulantFrobeniusApproximationLinear (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := circulantFrobeniusApproximation
  map_add' := by
    intro A B
    simp only [circulantFrobeniusApproximation_eq_circulant_coeffs]
    rw [← Matrix.circulant_add, Matrix.Fin.circulant_inj]
    ext j
    simp only [Pi.add_apply, circulantFrobeniusCoeffs_apply, inner_add_left, mul_add]
  map_smul' := by
    intro c A
    simp only [circulantFrobeniusApproximation_eq_circulant_coeffs]
    rw [← Matrix.circulant_smul, Matrix.Fin.circulant_inj]
    ext j
    simp only [RingHom.id_apply, Pi.smul_apply, circulantFrobeniusCoeffs_apply,
      inner_smul_left_eq_smul, smul_eq_mul]
    ac_rfl

/-- Applying the bundled linear endomorphism gives the Frobenius circulant approximation. -/
@[simp] theorem circulantFrobeniusApproximationLinear_apply {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    circulantFrobeniusApproximationLinear n A = circulantFrobeniusApproximation A := rfl

/-- The coefficient at `j` averages the entries of the wrapped diagonal with row minus column
equal to `j`. -/
theorem circulantFrobeniusCoeffs_apply_diagonalAverage {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    circulantFrobeniusCoeffs A j = (1 / (n : ℝ)) * ∑ k : Fin n, A (k + j) k := by
  rw [circulantFrobeniusCoeffs_apply, circulantRightShift_pow_eq_circulant_single_one,
    frobenius_inner_eq_sum_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [circulant_single_one_apply]
  rw [Finset.sum_eq_single_of_mem (k + j) (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    simp [hi]

/-- The entry of a real Toeplitz matrix at row `k + j` and column `k` is `t j` when
the sum of the natural indices is less than `n`, and `t (j - n)` otherwise. -/
lemma toeplitzByDiag_apply_wrappedDiagonal
    {n : ℕ} (t : ℤ → ℝ) (j k : Fin n) :
    toeplitzByDiag n t (k + j) k =
      if (k : ℕ) + (j : ℕ) < n then
        t ((j : ℕ) : ℤ)
      else
        t (((j : ℕ) : ℤ) - (n : ℤ)) := by
  -- Rewrite the shifted row index into its wrapped integer normal form.
  rw [toeplitzByDiag_apply, Fin.coe_int_add_eq_ite]
  by_cases hwrap : (k : ℕ) + (j : ℕ) < n
  · -- Before the wrap, the Toeplitz offset is exactly `j`.
    have hoffset : (((k : ℕ) : ℤ) + (j : ℕ) : ℤ) - (k : ℕ) = ((j : ℕ) : ℤ) := by
      omega
    simp [hwrap, hoffset]
  · -- After the wrap, one full copy of `n` has been subtracted from the offset.
    have hoffset :
        ((((k : ℕ) : ℤ) + (j : ℕ) : ℤ) - (n : ℤ)) - (k : ℕ) =
          ((j : ℕ) : ℤ) - (n : ℤ) := by
      omega
    simpa [hwrap] using congrArg t hoffset

/-- The sum along the wrapped diagonal of offset `j` in a real Toeplitz matrix counts
`n - j` entries with kernel value `t j` and `j` entries with value `t (j - n)`. -/
lemma sum_toeplitzByDiag_wrappedDiagonal
    {n : ℕ} (t : ℤ → ℝ) (j : Fin n) :
    ∑ k : Fin n, toeplitzByDiag n t (k + j) k =
      (((n - (j : ℕ) : ℕ) : ℝ) * t ((j : ℕ) : ℤ)) +
        (((j : ℕ) : ℝ) * t (((j : ℕ) : ℤ) - (n : ℤ))) := by
  -- Replace each wrapped diagonal entry by its two-case Toeplitz value.
  calc
    ∑ k : Fin n, toeplitzByDiag n t (k + j) k
        = ∑ k : Fin n,
            if (k : ℕ) + (j : ℕ) < n then
              t ((j : ℕ) : ℤ)
            else
              t (((j : ℕ) : ℤ) - (n : ℤ)) := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            exact toeplitzByDiag_apply_wrappedDiagonal t j k
    _ = Finset.sum (Finset.range n) (fun k ↦
          if k + (j : ℕ) < n then
            t ((j : ℕ) : ℤ)
          else
            t (((j : ℕ) : ℤ) - (n : ℤ))) := by
          rw [Fin.sum_univ_eq_sum_range fun k ↦
            if k + (j : ℕ) < n then
              t ((j : ℕ) : ℤ)
            else
              t (((j : ℕ) : ℤ) - (n : ℤ))]
    _ = Finset.sum (Finset.range (n - (j : ℕ)))
          (fun k ↦
            if k + (j : ℕ) < n then
              t ((j : ℕ) : ℤ)
            else
              t (((j : ℕ) : ℤ) - (n : ℤ))) +
          Finset.sum (Finset.range (j : ℕ))
            (fun k ↦
              if (n - (j : ℕ) + k) + (j : ℕ) < n then
                t ((j : ℕ) : ℤ)
              else
                t (((j : ℕ) : ℤ) - (n : ℤ))) := by
          -- Split the natural range at the unique wrap point `n - j`.
          let f : ℕ → ℝ := fun k ↦
            if k + (j : ℕ) < n then
              t ((j : ℕ) : ℤ)
            else
              t (((j : ℕ) : ℤ) - (n : ℤ))
          simpa [f, Nat.sub_add_cancel (Nat.le_of_lt j.2)] using
            (Finset.sum_range_add (f := f) (n - (j : ℕ)) (j : ℕ))
    _ = Finset.sum (Finset.range (n - (j : ℕ))) (fun _ ↦ t ((j : ℕ) : ℤ)) +
          Finset.sum (Finset.range (j : ℕ)) (fun _ ↦ t (((j : ℕ) : ℤ) - (n : ℤ))) := by
          -- Normalize each block to its constant Toeplitz value.
          congr 1
          · refine Finset.sum_congr rfl ?_
            intro k hk
            have hklt : k < n - (j : ℕ) := Finset.mem_range.mp hk
            have hlt : k + (j : ℕ) < n := by
              omega
            simp [hlt]
          · refine Finset.sum_congr rfl ?_
            intro k hk
            have hklt : k < (j : ℕ) := Finset.mem_range.mp hk
            have hnot : ¬ ((n - (j : ℕ) + k) + (j : ℕ) < n) := by
              omega
            simp [hnot]
    _ = (((n - (j : ℕ) : ℕ) : ℝ) * t ((j : ℕ) : ℤ)) +
          (((j : ℕ) : ℝ) * t (((j : ℕ) : ℤ) - (n : ℤ))) := by
          -- Evaluate the two constant blocks by their cardinalities.
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_comm]

/-- The Frobenius circulant coefficient at `j` of a real Toeplitz matrix is the
weighted average of `t j` and `t (j - n)` with respective counts `n - j` and `j`. -/
theorem circulantFrobeniusCoeffs_toeplitzByDiag
    {n : ℕ} (t : ℤ → ℝ) (j : Fin n) :
    circulantFrobeniusCoeffs (toeplitzByDiag n t) j =
      ((((n - (j : ℕ) : ℕ) : ℝ) * t ((j : ℕ) : ℤ)) +
          (((j : ℕ) : ℝ) * t (((j : ℕ) : ℤ) - (n : ℤ)))) / (n : ℝ) := by
  -- Rewrite the Frobenius coefficient as a wrapped diagonal average.
  calc
    circulantFrobeniusCoeffs (toeplitzByDiag n t) j
        = (1 / (n : ℝ)) * ∑ k : Fin n, toeplitzByDiag n t (k + j) k := by
            exact circulantFrobeniusCoeffs_apply_diagonalAverage (toeplitzByDiag n t) j
    _ = (1 / (n : ℝ)) *
          ((((n - (j : ℕ) : ℕ) : ℝ) * t ((j : ℕ) : ℤ)) +
            (((j : ℕ) : ℝ) * t (((j : ℕ) : ℤ) - (n : ℤ)))) := by
          rw [sum_toeplitzByDiag_wrappedDiagonal]
    _ = ((((n - (j : ℕ) : ℕ) : ℝ) * t ((j : ℕ) : ℤ)) +
          (((j : ℕ) : ℝ) * t (((j : ℕ) : ℤ) - (n : ℤ)))) / (n : ℝ) := by
          ring

/-- The Frobenius circulant approximation of a real Toeplitz matrix is generated by
the weighted diagonal averages, with counts `n - j` and `j` at each offset `j`. -/
theorem circulantFrobeniusApproximation_toeplitzByDiag
    {n : ℕ} (t : ℤ → ℝ) :
    circulantFrobeniusApproximation (toeplitzByDiag n t) =
      circulant
        (fun j : Fin n ↦
          ((((n - (j : ℕ) : ℕ) : ℝ) * t ((j : ℕ) : ℤ)) +
              (((j : ℕ) : ℝ) * t (((j : ℕ) : ℤ) - (n : ℤ)))) / (n : ℝ)) := by
  rw [circulantFrobeniusApproximation_eq_circulant_coeffs, Fin.circulant_inj]
  ext j
  exact circulantFrobeniusCoeffs_toeplitzByDiag t j

/-- Extracting the Frobenius coefficients of a circulant matrix recovers its generating vector. -/
theorem circulantFrobeniusCoeffs_circulant {n : ℕ} (c : Fin n → ℝ) :
    circulantFrobeniusCoeffs (Matrix.circulant c) = c := by
  ext j
  cases n with
  | zero => exact j.elim0
  | succ n =>
      rw [circulantFrobeniusCoeffs_apply_diagonalAverage]
      have hdiag (k : Fin (n + 1)) : Matrix.circulant c (k + j) k = c j := by
        rw [Matrix.circulant_apply, add_comm k j, add_sub_cancel_right]
      simp_rw [hdiag]
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc
        (1 / ((n + 1 : ℕ) : ℝ)) * ∑ _k : Fin (n + 1), c j =
            (1 / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) * c j) := by simp
        _ = c j := by field_simp

/-- An entry of the Frobenius circulant approximation averages the entries obtained by shifting
both indices cyclically by the same amount. -/
theorem circulantFrobeniusApproximation_apply_diagonalAverage {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    circulantFrobeniusApproximation A i j =
      (1 / (n : ℝ)) * ∑ k : Fin n, A (k + i) (k + j) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
      rw [circulantFrobeniusApproximation_eq_circulant_coeffs, Matrix.circulant_apply,
        circulantFrobeniusCoeffs_apply_diagonalAverage]
      refine congrArg ((1 / ((n + 1 : ℕ) : ℝ)) * ·) ?_
      -- Reindex the wrapped diagonal by subtracting the column index.
      let e : Fin (n + 1) → Fin (n + 1) := fun k ↦ k - j
      have hleft : Function.LeftInverse (fun x : Fin (n + 1) ↦ x + j) e := by
        intro x
        simp [e]
      have he : Function.Bijective e := by
        refine ⟨hleft.injective, ?_⟩
        intro k
        exact ⟨k + j, by simp [e]⟩
      exact Fintype.sum_bijective e he
        (fun k ↦ A (k + (i - j)) k) (fun k ↦ A (k + i) (k + j))
        (fun k ↦ by
          have hrow : e k + i = k + (i - j) := by
            dsimp [e]
            abel
          have hcol : e k + j = k := hleft k
          rw [hrow, hcol])

/-- The Frobenius circulant approximation is the average of the simultaneous cyclic row and
column reindexings of the input matrix. -/
theorem circulantFrobeniusApproximation_eq_avg_shiftedSubmatrices {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    circulantFrobeniusApproximation A =
      (1 / (n : ℝ)) • ∑ k : Fin n, A.submatrix (fun i ↦ k + i) (fun j ↦ k + j) := by
  ext i j
  rw [circulantFrobeniusApproximation_apply_diagonalAverage, Matrix.smul_apply, Matrix.sum_apply]
  rfl

/-- The Frobenius circulant approximation fixes each element of the real circulant submodule. -/
theorem circulantFrobeniusApproximation_eq_self_of_mem_circulantSubmodule {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ circulantSubmodule ℝ n) :
    circulantFrobeniusApproximation A = A := by
  rcases mem_circulantSubmodule_iff.mp hA with ⟨c, rfl⟩
  rw [circulantFrobeniusApproximation_eq_circulant_coeffs, circulantFrobeniusCoeffs_circulant]

/-- The Frobenius circulant approximation preserves addition. -/
theorem circulantFrobeniusApproximation_map_add {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    circulantFrobeniusApproximation (A + B) =
      circulantFrobeniusApproximation A + circulantFrobeniusApproximation B := by
  simpa only [circulantFrobeniusApproximationLinear_apply] using
    (circulantFrobeniusApproximationLinear n).map_add A B

/-- The Frobenius circulant approximation commutes with real scalar multiplication. -/
theorem circulantFrobeniusApproximation_map_smul {n : ℕ}
    (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    circulantFrobeniusApproximation (c • A) = c • circulantFrobeniusApproximation A := by
  simpa only [circulantFrobeniusApproximationLinear_apply] using
    (circulantFrobeniusApproximationLinear n).map_smul c A

/-- The real Frobenius circulant approximation is a linear projection onto the circulant
submodule. -/
theorem circulantFrobeniusApproximation_isProj (n : ℕ) :
    LinearMap.IsProj (circulantSubmodule ℝ n) (circulantFrobeniusApproximationLinear n) :=
  ⟨circulantFrobeniusApproximation_mem_circulantSubmodule,
    fun _ hA ↦ circulantFrobeniusApproximation_eq_self_of_mem_circulantSubmodule hA⟩

/-- The range of the real Frobenius circulant approximation is the circulant submodule. -/
theorem circulantFrobeniusApproximationLinear_range_eq_circulantSubmodule (n : ℕ) :
    (circulantFrobeniusApproximationLinear n).range = circulantSubmodule ℝ n :=
  (circulantFrobeniusApproximation_isProj n).range

/-- The Frobenius circulant approximation of a symmetric real matrix is symmetric. -/
theorem circulantFrobeniusApproximation_isSymm {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (circulantFrobeniusApproximation A).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rw [circulantFrobeniusApproximation_apply_diagonalAverage,
    circulantFrobeniusApproximation_apply_diagonalAverage]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ hA.apply (k + i) (k + j)

/-- The Frobenius circulant approximation of a positive-definite real matrix is positive definite. -/
theorem circulantFrobeniusApproximation_posDef {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (circulantFrobeniusApproximation A).PosDef := by
  cases n with
  | zero =>
      have hEq : circulantFrobeniusApproximation A = A := Subsingleton.elim _ _
      rwa [hEq]
  | succ n =>
      rw [circulantFrobeniusApproximation_eq_avg_shiftedSubmatrices]
      have hs : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
      have hsum :
          (∑ k : Fin (n + 1), A.submatrix (fun i ↦ k + i) (fun j ↦ k + j)).PosDef :=
        Matrix.posDef_sum hs fun k _ ↦ hA.submatrix fun _ _ h ↦ add_left_cancel h
      exact hsum.smul (show 0 < 1 / ((n + 1 : ℕ) : ℝ) by positivity)

/-- The real matrix `Matrix.circulantFrobeniusApproximation A`, viewed over `ℂ`, is circulant. -/
theorem circulantFrobeniusApproximation_mem_circulantMatrices
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (circulantFrobeniusApproximation A).map Complex.ofReal ∈ circulantMatrices n := by
  rw [mem_circulantMatrices_iff]
  refine ⟨fun j ↦ Complex.ofReal (circulantFrobeniusCoeffs A j), ?_⟩
  rw [circulantFrobeniusApproximation_eq_circulant_coeffs, Matrix.map_circulant]

/-- Entrywise complexification commutes with taking powers of the circulant right shift. -/
private theorem map_circulantRightShift_pow_ofReal (n m : ℕ) :
    ((Matrix.circulantRightShift (α := ℝ) n) ^ m).map Complex.ofReal =
      (Matrix.circulantRightShift (α := ℂ) n) ^ m := by
  have hshift : (Matrix.circulantRightShift (α := ℝ) n).map Complex.ofRealHom =
      Matrix.circulantRightShift (α := ℂ) n := by
    change (Matrix.circulant (fun i : Fin n ↦ if i.1 = 1 % n then (1 : ℝ) else 0)).map
        Complex.ofRealHom =
      Matrix.circulant (fun i : Fin n ↦ if i.1 = 1 % n then (1 : ℂ) else 0)
    rw [Matrix.map_circulant]
    refine congrArg Matrix.circulant (funext fun i ↦ ?_)
    split <;> simp
  change ((Matrix.circulantRightShift (α := ℝ) n) ^ m).map Complex.ofRealHom = _
  rw [Matrix.map_pow, hshift]

/-- The complexification of the explicit real circulant approximation of `A` is a best
approximation to the complexification of `A` among all complex circulant matrices in
Frobenius norm. -/
theorem circulantFrobeniusApproximation_isBest
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsBestCirculantApproximation (A.map Complex.ofReal)
      ((circulantFrobeniusApproximation A).map Complex.ofReal) := by
  refine ⟨circulantFrobeniusApproximation_mem_circulantMatrices A, isMinOn_iff.mpr ?_⟩
  intro M hM
  rw [mem_circulantMatrices_iff] at hM
  rcases hM with ⟨c, rfl⟩
  let U : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  let C : Matrix (Fin n) (Fin n) ℂ := (circulantFrobeniusApproximation A).map Complex.ofReal
  let coeffs : Fin n → ℂ := fun j ↦ Complex.ofReal (circulantFrobeniusCoeffs A j)
  let basis : Fin n → Matrix (Fin n) (Fin n) ℂ := fun j ↦
    (((Matrix.circulantRightShift n : Matrix (Fin n) (Fin n) ℝ) ^ (j : ℕ)).map Complex.ofReal)
  have hbasis (j : Fin n) : basis j = (Matrix.circulantRightShift (α := ℂ) n) ^ (j : ℕ) :=
    map_circulantRightShift_pow_ofReal n j
  have hCdecomp : C = ∑ j : Fin n, coeffs j • basis j := by
    -- Expand the candidate circulant matrix in the right-shift basis.
    dsimp only [C]
    rw [circulantFrobeniusApproximation_eq_circulant_coeffs, Matrix.map_circulant]
    simpa only [hbasis] using circulant_eq_sum_circulantRightShift_pow coeffs
  have horth_basis : ∀ k : Fin n, inner ℂ (U - C) (basis k) = 0 := by
    intro k
    have hU :
        inner ℂ U (basis k) =
          Complex.ofReal (inner ℝ A ((Matrix.circulantRightShift n) ^ (k : ℕ))) := by
      simpa [U, basis] using frobenius_inner_map_ofReal A ((Matrix.circulantRightShift n) ^ (k : ℕ))
    have hC_inner :
        inner ℂ C (basis k) = coeffs k * (n : ℂ) := by
      rw [hCdecomp, sum_inner]
      rw [Finset.sum_eq_single k]
      · rw [inner_smul_left, inner_complexified_circulantRightShift_powers]
        simp [coeffs]
      · intro j _ hjk
        rw [inner_smul_left, inner_complexified_circulantRightShift_powers]
        simp [hjk]
      · simp [basis, coeffs]
    have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le k.1) k.2
    have hn_ne : (n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hn_pos
    have hcoeff :
        coeffs k * (n : ℂ) = Complex.ofReal (inner ℝ A ((Matrix.circulantRightShift n) ^ (k : ℕ))) := by
      have hmul :
          ((1 / (n : ℝ)) * inner ℝ A ((Matrix.circulantRightShift n) ^ (k : ℕ))) * (n : ℝ) =
            inner ℝ A ((Matrix.circulantRightShift n) ^ (k : ℕ)) := by
        field_simp [hn_ne]
      simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, coeffs,
        circulantFrobeniusCoeffs_apply] using congrArg Complex.ofReal hmul
    rw [inner_sub_left, hU, hC_inner, hcoeff]
    simp
  have horth_circulant :
      ∀ d : Fin n → ℂ, inner ℂ (U - C) (Matrix.circulant d) = 0 := by
    intro d
    rw [circulant_eq_sum_circulantRightShift_pow, inner_sum]
    refine Finset.sum_eq_zero ?_
    intro j _
    rw [inner_smul_right, ← hbasis j, horth_basis j]
    simp
  have horth_C : inner ℂ (U - C) C = 0 := by
    simpa only [C, circulantFrobeniusApproximation_eq_circulant_coeffs, Matrix.map_circulant] using
      horth_circulant coeffs
  have horth_M : inner ℂ (U - C) (Matrix.circulant c) = 0 := horth_circulant c
  have horth_diff : inner ℂ (U - C) (C - Matrix.circulant c) = 0 := by
    rw [inner_sub_right, horth_C, horth_M]
    simp
  have hsplit : U - Matrix.circulant c = (U - C) + (C - Matrix.circulant c) := by
    abel
  have hsq :
      ‖U - Matrix.circulant c‖ * ‖U - Matrix.circulant c‖ =
        ‖U - C‖ * ‖U - C‖ +
          ‖C - Matrix.circulant c‖ * ‖C - Matrix.circulant c‖ := by
    rw [hsplit]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (U - C) (C - Matrix.circulant c)
      horth_diff
  change ‖C - U‖ ≤ ‖Matrix.circulant c - U‖
  rw [norm_sub_rev C U, norm_sub_rev (Matrix.circulant c) U]
  have hle_sq :
      ‖U - C‖ * ‖U - C‖ ≤ ‖U - Matrix.circulant c‖ * ‖U - Matrix.circulant c‖ := by
    rw [hsq]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hle_sq

/-- The complexification of `Matrix.circulantFrobeniusApproximation A` minimizes the
Frobenius-distance objective on circulant matrices. -/
theorem circulantFrobeniusApproximation_isMinOn
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsMinOn (circulantApproximationObjective (A.map Complex.ofReal)) (circulantMatrices n)
      ((circulantFrobeniusApproximation A).map Complex.ofReal) :=
  (circulantFrobeniusApproximation_isBest A).optimal

end Matrix
