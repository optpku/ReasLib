/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import ReasLib.Analysis.Matrix.EuclideanAction
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The precision-form Gauss–Markov operator

For a design matrix `K` and noise covariance `C_N`, this module defines
the data-to-parameter matrix `(Kᵀ C_N⁻¹ K)⁻¹ Kᵀ C_N⁻¹`. The defining
identity holds for all matrices of the given sizes because the matrix
inverse is total and takes singular matrices to zero. For an injective design
and positive definite covariance, we prove the left-inverse and weighted
transpose identities and decompose the trace for any left-inverse coefficient.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

noncomputable section

open scoped Matrix

namespace LinearGaussian

universe u v

section

variable {m : Type u} {n : Type v}
variable [Fintype m] [DecidableEq m]
variable [Fintype n] [DecidableEq n]

/-- The precision-form Gauss–Markov operator matrix `(Kᵀ * C_N⁻¹ * K)⁻¹ * Kᵀ * C_N⁻¹`
for a real design matrix `K` and noise covariance matrix `C_N`. Each inverse is the total
matrix inverse, which is zero on singular matrices. -/
@[expose] def gaussMarkovOperator (K : Matrix m n ℝ) (C_N : Matrix m m ℝ) : Matrix n m ℝ :=
  (Kᵀ * C_N⁻¹ * K)⁻¹ * Kᵀ * C_N⁻¹

/-- The defining formula for the precision-form Gauss–Markov operator holds for any real
design and noise covariance matrices of the indicated sizes. -/
theorem gaussMarkovOperator_def (K : Matrix m n ℝ) (C_N : Matrix m m ℝ) :
    gaussMarkovOperator K C_N = (Kᵀ * C_N⁻¹ * K)⁻¹ * Kᵀ * C_N⁻¹ := by
  rfl

/-- The precision-weighted Gram matrix is positive definite when the real design
has injective Euclidean action and the noise covariance is positive definite. -/
private lemma precisionGram_posDef
    {K : Matrix m n ℝ} {C_N : Matrix m m ℝ}
    (h_fullRank : Function.Injective K.toEuclideanLin)
    (hC_N_posDef : C_N.PosDef) :
    (Kᵀ * C_N⁻¹ * K).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_mul_same hC_N_posDef.inv
      (Matrix.mulVec_injective_of_toEuclideanLin_injective K h_fullRank)

/-- The precision-form Gauss–Markov operator is a left inverse of the design matrix
when its Euclidean action is injective and the noise covariance is positive definite. -/
lemma gaussMarkovOperator_mul_eq_one
    {K : Matrix m n ℝ} {C_N : Matrix m m ℝ}
    (h_fullRank : Function.Injective K.toEuclideanLin)
    (hC_N_posDef : C_N.PosDef) :
    gaussMarkovOperator K C_N * K = 1 := by
  have hGpos := precisionGram_posDef h_fullRank hC_N_posDef
  have hG : IsUnit (Kᵀ * C_N⁻¹ * K).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hGpos.det_pos)
  rw [gaussMarkovOperator_def,
    show (Kᵀ * C_N⁻¹ * K)⁻¹ * Kᵀ * C_N⁻¹ * K = (Kᵀ * C_N⁻¹ * K)⁻¹ * (Kᵀ * C_N⁻¹ * K) by
      simp only [Matrix.mul_assoc],
    Matrix.nonsing_inv_mul (A := Kᵀ * C_N⁻¹ * K) hG]

/-- For an injective design and positive definite noise covariance, multiplying the transpose
of the Gauss–Markov operator by the covariance gives the design times the inverse
precision-weighted Gram matrix. -/
lemma mul_gaussMarkovOperator_transpose
    {K : Matrix m n ℝ} {C_N : Matrix m m ℝ}
    (h_fullRank : Function.Injective K.toEuclideanLin)
    (hC_N_posDef : C_N.PosDef) :
    C_N * (gaussMarkovOperator K C_N)ᵀ =
      K * (Kᵀ * C_N⁻¹ * K)⁻¹ := by
  have hCN : C_Nᵀ = C_N := (Matrix.isHermitian_iff_isSymm.mp hC_N_posDef.1).eq
  have hCNinv : (C_N⁻¹)ᵀ = C_N⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hCN]
  have hGsymm : (Kᵀ * C_N⁻¹ * K)ᵀ = Kᵀ * C_N⁻¹ * K :=
    (Matrix.isHermitian_iff_isSymm.mp (precisionGram_posDef h_fullRank hC_N_posDef).1).eq
  have hGinvT : ((Kᵀ * C_N⁻¹ * K)⁻¹)ᵀ = (Kᵀ * C_N⁻¹ * K)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hGsymm]
  have hBtrans : (gaussMarkovOperator K C_N)ᵀ =
      C_N⁻¹ * K * (Kᵀ * C_N⁻¹ * K)⁻¹ := by
    rw [gaussMarkovOperator_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hCNinv, hGinvT]
    simp only [Matrix.mul_assoc]
  have hCNunit : IsUnit C_N.det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hC_N_posDef.det_pos)
  rw [hBtrans,
    show C_N * (C_N⁻¹ * K * (Kᵀ * C_N⁻¹ * K)⁻¹) =
      C_N * C_N⁻¹ * K * (Kᵀ * C_N⁻¹ * K)⁻¹ by simp only [Matrix.mul_assoc],
    Matrix.mul_nonsing_inv (A := C_N) hCNunit, Matrix.one_mul]

/-- For a left inverse of an injective design and a positive definite noise covariance,
the covariance trace is the Gauss–Markov trace plus the quadratic trace of the
difference from the Gauss–Markov coefficient. -/
lemma trace_eq_gaussMarkov_add
    {K : Matrix m n ℝ} {C_N : Matrix m m ℝ} (B : Matrix n m ℝ)
    (h_fullRank : Function.Injective K.toEuclideanLin)
    (hC_N_posDef : C_N.PosDef)
    (hBK : B * K = 1) :
    Matrix.trace (B * C_N * Bᵀ) =
      Matrix.trace
          (gaussMarkovOperator K C_N * C_N * (gaussMarkovOperator K C_N)ᵀ) +
        Matrix.trace
          ((B - gaussMarkovOperator K C_N) * C_N * (B - gaussMarkovOperator K C_N)ᵀ) := by
  let B0 : Matrix n m ℝ := gaussMarkovOperator K C_N
  let G : Matrix n n ℝ := Kᵀ * C_N⁻¹ * K
  have hB0K : B0 * K = 1 :=
    gaussMarkovOperator_mul_eq_one h_fullRank hC_N_posDef
  have hC_N_transpose : C_Nᵀ = C_N :=
    (Matrix.isHermitian_iff_isSymm.mp hC_N_posDef.1).eq
  have hCovTranspose : C_N * B0ᵀ = K * G⁻¹ := by
    simpa [B0, G] using
      mul_gaussMarkovOperator_transpose h_fullRank hC_N_posDef
  let M : Matrix n m ℝ := B - B0
  have hMK : M * K = 0 := by
    -- The perturbation matrix lies in the nullspace imposed by the unbiasedness constraint.
    simp [M, Matrix.sub_mul, hBK, hB0K]
  have hMixedRight : M * C_N * B0ᵀ = 0 := by
    -- Rewrite the covariance-side term through `C_N * B0ᵀ = K * G⁻¹` and use `M * K = 0`.
    calc
      M * C_N * B0ᵀ = M * (C_N * B0ᵀ) := by rw [Matrix.mul_assoc]
      _ = M * (K * G⁻¹) := by rw [hCovTranspose]
      _ = (M * K) * G⁻¹ := by rw [← Matrix.mul_assoc]
      _ = 0 := by simp [hMK]
  have hMixedLeft : B0 * C_N * Mᵀ = 0 := by
    -- The left mixed term is the transpose of the right mixed term.
    have hTranspose := congrArg Matrix.transpose hMixedRight
    simpa [Matrix.transpose_mul, hC_N_transpose, Matrix.mul_assoc] using hTranspose
  have hDecomp : B = B0 + M := by
    simp [B0, M]
  have hTraceRight :
      Matrix.trace (B * C_N * B0ᵀ) = Matrix.trace (B0 * C_N * B0ᵀ) := by
    -- Expand the right mixed trace and discard the vanishing perturbation term.
    calc
      Matrix.trace (B * C_N * B0ᵀ)
          = Matrix.trace ((B0 + M) * C_N * B0ᵀ) := by rw [hDecomp]
      _ = Matrix.trace ((B0 * C_N + M * C_N) * B0ᵀ) := by
            rw [Matrix.add_mul]
      _ = Matrix.trace (B0 * C_N * B0ᵀ + M * C_N * B0ᵀ) := by
            rw [Matrix.add_mul]
      _ = Matrix.trace (B0 * C_N * B0ᵀ) := by
            rw [Matrix.trace_add, hMixedRight]
            simp
  have hTraceLeft :
      Matrix.trace (B0 * C_N * Bᵀ) = Matrix.trace (B0 * C_N * B0ᵀ) := by
    -- Expand the left mixed trace and discard the transposed vanishing term.
    calc
      Matrix.trace (B0 * C_N * Bᵀ)
          = Matrix.trace (B0 * C_N * (B0 + M)ᵀ) := by rw [hDecomp]
      _ = Matrix.trace (B0 * C_N * (B0ᵀ + Mᵀ)) := by rw [Matrix.transpose_add]
      _ = Matrix.trace (B0 * C_N * B0ᵀ + B0 * C_N * Mᵀ) := by
            rw [Matrix.mul_add]
      _ = Matrix.trace (B0 * C_N * B0ᵀ) := by
            rw [Matrix.trace_add, hMixedLeft]
            simp
  have hRemainder :
      Matrix.trace (M * C_N * Mᵀ) =
        Matrix.trace (B * C_N * Bᵀ) -
          Matrix.trace (B * C_N * B0ᵀ) -
          Matrix.trace (B0 * C_N * Bᵀ) +
          Matrix.trace (B0 * C_N * B0ᵀ) := by
    -- Expand the perturbation square using distributivity.
    calc
      Matrix.trace (M * C_N * Mᵀ)
          = Matrix.trace (((B - B0) * C_N) * (B - B0)ᵀ) := by
              simp [M, Matrix.mul_assoc]
      _ = Matrix.trace (((B * C_N) - (B0 * C_N)) * (Bᵀ - B0ᵀ)) := by
            simp [Matrix.sub_mul, Matrix.transpose_sub]
      _ = Matrix.trace (((B * C_N) * Bᵀ - (B * C_N) * B0ᵀ) -
            ((B0 * C_N) * Bᵀ - (B0 * C_N) * B0ᵀ)) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      _ = Matrix.trace ((B * C_N) * Bᵀ - (B * C_N) * B0ᵀ) -
            Matrix.trace ((B0 * C_N) * Bᵀ - (B0 * C_N) * B0ᵀ) := by
            rw [Matrix.trace_sub]
      _ = (Matrix.trace ((B * C_N) * Bᵀ) - Matrix.trace ((B * C_N) * B0ᵀ)) -
            (Matrix.trace ((B0 * C_N) * Bᵀ) - Matrix.trace ((B0 * C_N) * B0ᵀ)) := by
            rw [Matrix.trace_sub, Matrix.trace_sub]
      _ = _ := by ring
  -- After substituting the vanishing mixed traces, only the quadratic remainder survives.
  rw [hTraceRight, hTraceLeft] at hRemainder
  linarith

end

end LinearGaussian
