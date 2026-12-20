/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Analysis.Matrix.PosDef
import ReasLib.Analysis.Matrix.SpectrumExtrema

/-!
# Eigenvalue bounds and spectral condition numbers

For a nonempty real Hermitian matrix, the first and last entries of the
decreasing eigenvalue list give the spectral endpoints. All eigenvalues
and all Rayleigh quotients of nonzero vectors lie in the closed interval
between those endpoints.

The module defines the spectral condition number as the largest
eigenvalue divided by the smallest and proves that both endpoints are
positive for positive-definite matrices.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 7.
-/

noncomputable section

@[expose] public section

namespace Matrix

variable {n : ℕ}

/-- The largest ordered eigenvalue of a Hermitian real matrix. -/
def largestHermitianEigenvalue {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) : ℝ :=
  hA.eigenvalues₀ ⟨0, by simpa using hn⟩

/-- The largest ordered Hermitian eigenvalue is the first entry of the decreasing eigenvalue list. -/
@[simp] theorem largestHermitianEigenvalue_eq
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) :
    largestHermitianEigenvalue hA hn = hA.eigenvalues₀ ⟨0, by simpa using hn⟩ :=
  rfl

/-- The smallest ordered eigenvalue of a Hermitian real matrix. -/
def smallestHermitianEigenvalue {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) : ℝ :=
  hA.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩

/-- The smallest ordered Hermitian eigenvalue is the last entry of the decreasing eigenvalue list. -/
@[simp] theorem smallestHermitianEigenvalue_eq
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) :
    smallestHermitianEigenvalue hA hn =
      hA.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩ :=
  rfl

/-- The spectral condition number of a Hermitian real matrix, expressed as the ratio of its
largest and smallest ordered eigenvalues. -/
def hermitianSpectralConditionNumber {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) : ℝ :=
  largestHermitianEigenvalue hA hn / smallestHermitianEigenvalue hA hn

/-- The Hermitian spectral condition number equals the largest ordered eigenvalue divided by
the smallest. -/
@[simp] theorem hermitianSpectralConditionNumber_eq
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) :
    hermitianSpectralConditionNumber hA hn =
      largestHermitianEigenvalue hA hn / smallestHermitianEigenvalue hA hn :=
  rfl

/-- The spectral condition number of a positive-definite real matrix, expressed as the ratio of
its largest and smallest ordered eigenvalues. -/
def posDefSpectralConditionNumber {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hn : 0 < n) : ℝ :=
  hermitianSpectralConditionNumber hA.1 hn

/-- The positive-definite spectral condition number equals the Hermitian spectral condition number
computed with the Hermitian proof supplied by positive definiteness. -/
@[simp] theorem posDefSpectralConditionNumber_eq
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hn : 0 < n) :
    posDefSpectralConditionNumber hA hn = hermitianSpectralConditionNumber hA.1 hn :=
  rfl

/-- Every eigenvalue of a real Hermitian matrix lies in the closed interval between
its smallest and largest ordered eigenvalues. -/
theorem IsHermitian.eigenvalues_mem_Icc_endpoints
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) (i : Fin n) :
    hA.eigenvalues i ∈ Set.Icc (smallestHermitianEigenvalue hA hn)
      (largestHermitianEigenvalue hA hn) := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin n))) (β := Fin n) (by simp)
  let j : Fin (Fintype.card (Fin n)) := e.symm i
  have hEigenvalue :
      hA.eigenvalues i = hA.eigenvalues₀ j := by
    simp [Matrix.IsHermitian.eigenvalues, e, j]
  constructor
  · -- The transported index `j` is below the last entry, so antitonicity gives the lower bound.
    rw [hEigenvalue, smallestHermitianEigenvalue_eq]
    have hj_last :
        j ≤ (⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩ :
          Fin (Fintype.card (Fin n))) := by
      rw [Fin.le_iff_val_le_val]
      exact Nat.le_pred_of_lt (by simpa using j.isLt)
    exact
      hA.eigenvalues₀_antitone hj_last
  · -- The same antitonicity bound from the first entry gives the upper endpoint control.
    rw [hEigenvalue, largestHermitianEigenvalue_eq]
    have hzero_le : (⟨0, by simpa using hn⟩ : Fin (Fintype.card (Fin n))) ≤ j := by
      rw [Fin.le_iff_val_le_val]
      simp
    exact
      (hA.eigenvalues₀_antitone hzero_le)

/-- The Rayleigh quotient of a real Hermitian matrix at any nonzero vector lies
between its smallest and largest ordered eigenvalues. -/
theorem IsHermitian.rayleigh_mem_Icc_endpoints
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n)
    (u : EuclideanSpace ℝ (Fin n)) (hu : u ≠ 0) :
    inner ℝ (A.toEuclideanLin u) u / ‖u‖ ^ 2 ∈
      Set.Icc (smallestHermitianEigenvalue hA hn) (largestHermitianEigenvalue hA hn) := by
  let b := hA.eigenvectorBasis
  have hNorm :
      ‖u‖ ^ 2 = ∑ i : Fin n, (b.repr u i) ^ 2 := by
    simpa only [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
      (b.sum_sq_norm_inner_right u).symm
  have hQuad :
      inner ℝ (A.toEuclideanLin u) u =
        ∑ i : Fin n, hA.eigenvalues i * (b.repr u i) ^ 2 :=
    hA.inner_toEuclideanLin_eq_sum_eigenvalues u
  have hNormPos : 0 < ‖u‖ ^ 2 := by
    exact pow_pos (norm_pos_iff.mpr hu) 2
  have hLowerScaled :
      smallestHermitianEigenvalue hA hn * ‖u‖ ^ 2 ≤ inner ℝ (A.toEuclideanLin u) u := by
    -- Bound each eigenvalue term below by the smallest endpoint.
    calc
      smallestHermitianEigenvalue hA hn * ‖u‖ ^ 2 =
          ∑ i : Fin n, smallestHermitianEigenvalue hA hn * (b.repr u i) ^ 2 := by
            rw [hNorm, Finset.mul_sum]
      _ ≤ ∑ i : Fin n, hA.eigenvalues i * (b.repr u i) ^ 2 := by
            exact Finset.sum_le_sum fun i _ => by
              exact mul_le_mul_of_nonneg_right (hA.eigenvalues_mem_Icc_endpoints hn i).1
                (sq_nonneg _)
      _ = inner ℝ (A.toEuclideanLin u) u := hQuad.symm
  have hUpperScaled :
      inner ℝ (A.toEuclideanLin u) u ≤ largestHermitianEigenvalue hA hn * ‖u‖ ^ 2 := by
    -- The same termwise comparison bounds the Rayleigh quotient above by the top endpoint.
    calc
      inner ℝ (A.toEuclideanLin u) u =
          ∑ i : Fin n, hA.eigenvalues i * (b.repr u i) ^ 2 := hQuad
      _ ≤ ∑ i : Fin n, largestHermitianEigenvalue hA hn * (b.repr u i) ^ 2 := by
            exact Finset.sum_le_sum fun i _ => by
              exact mul_le_mul_of_nonneg_right (hA.eigenvalues_mem_Icc_endpoints hn i).2
                (sq_nonneg _)
      _ = largestHermitianEigenvalue hA hn * ‖u‖ ^ 2 := by
            rw [hNorm, Finset.mul_sum]
  constructor
  · -- Clear the positive denominator to recover the lower Rayleigh bound.
    exact (le_div_iff₀ hNormPos).2 (by simpa [mul_comm] using hLowerScaled)
  · -- Clear the same denominator for the upper Rayleigh bound.
    exact (div_le_iff₀ hNormPos).2 (by simpa [mul_comm] using hUpperScaled)

/-- The largest ordered eigenvalue is the matrix-indexed eigenvalue corresponding
to the first slot of the ordered list. -/
theorem largestHermitianEigenvalue_eq_publicEigenvalue
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) :
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin n))) (β := Fin n) (by simp)
    let iTop : Fin n := e ⟨0, by simpa using hn⟩
    hA.eigenvalues iTop = largestHermitianEigenvalue hA hn := by
  simp [Matrix.IsHermitian.eigenvalues, largestHermitianEigenvalue]

/-- The largest ordered eigenvalue of a real positive-definite matrix is positive. -/
theorem PosDef.largestHermitianEigenvalue_pos
    {A : Matrix (Fin n) (Fin n) ℝ} (hPos : A.PosDef) (hn : 0 < n) :
    0 < largestHermitianEigenvalue hPos.1 hn := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin n))) (β := Fin n) (by simp)
  let iTop : Fin n := e ⟨0, by simpa using hn⟩
  -- Use the public eigenvalue positivity at the transported top index.
  have hEigenvalue : hPos.1.eigenvalues iTop = largestHermitianEigenvalue hPos.1 hn := by
    simpa [e, iTop] using largestHermitianEigenvalue_eq_publicEigenvalue hPos.1 hn
  rw [← hEigenvalue]
  exact hPos.eigenvalues_pos iTop

/-- The smallest ordered eigenvalue is the matrix-indexed eigenvalue corresponding
to the last slot of the ordered list. -/
theorem smallestHermitianEigenvalue_eq_publicEigenvalue
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) :
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin n))) (β := Fin n) (by simp)
    let iBot : Fin n :=
      e ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩
    hA.eigenvalues iBot = smallestHermitianEigenvalue hA hn := by
  -- The bottom endpoint is recovered by the same inverse-index witness at the last ordered slot.
  simp [Matrix.IsHermitian.eigenvalues, smallestHermitianEigenvalue]

/-- The smallest ordered eigenvalue of a real positive-definite matrix is positive. -/
theorem PosDef.smallestHermitianEigenvalue_pos
    {A : Matrix (Fin n) (Fin n) ℝ} (hPos : A.PosDef) (hn : 0 < n) :
    0 < smallestHermitianEigenvalue hPos.1 hn := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin n))) (β := Fin n) (by simp)
  let iBot : Fin n := e ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩
  -- Rewrite the smallest endpoint to the matching public eigenvalue and use positivity there.
  have hEigenvalue : hPos.1.eigenvalues iBot = smallestHermitianEigenvalue hPos.1 hn := by
    simpa [e, iBot] using smallestHermitianEigenvalue_eq_publicEigenvalue hPos.1 hn
  rw [← hEigenvalue]
  exact hPos.eigenvalues_pos iBot

end Matrix
