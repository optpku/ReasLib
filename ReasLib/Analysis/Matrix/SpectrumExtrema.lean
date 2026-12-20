/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.Positive
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import ReasLib.Analysis.Matrix.EuclideanAction
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Ring

/-!
# Extremal eigenvalues of real symmetric matrices

`Matrix.lambdaMin` and `Matrix.lambdaMax` are the infimum and supremum of the real
spectrum. For a real symmetric matrix of positive dimension, these endpoints are
eigenvalues and bound every eigenvalue. Expanding a vector in an orthonormal eigenbasis
expresses the quadratic form as a weighted sum of squares. In the positive definite
case the endpoints are positive, their corresponding spectral shifts are positive
semidefinite, and they bound the Rayleigh quotient.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 2.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapters 1 and 3.
-/

public section

namespace Matrix

open Module.End

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The infimum of the real spectrum of the real square matrix `A`. -/
@[expose] noncomputable def lambdaMin (A : Matrix n n ℝ) : ℝ :=
  sInf (spectrum ℝ A)

/-- The supremum of the real spectrum of the real square matrix `A`. -/
@[expose] noncomputable def lambdaMax (A : Matrix n n ℝ) : ℝ :=
  sSup (spectrum ℝ A)

scoped notation "λ_min(" A ")" => Matrix.lambdaMin A
scoped notation "λ_max(" A ")" => Matrix.lambdaMax A

/-- `λ_min(A)` is the infimum of the real spectrum of `A`. -/
theorem lambdaMin_eq_sInf_spectrum (A : Matrix n n ℝ) :
    λ_min(A) = sInf (spectrum ℝ A) := by
  -- This is just the definition of `λ_min`.
  rfl

/-- `λ_max(A)` is the supremum of the real spectrum of `A`. -/
theorem lambdaMax_eq_sSup_spectrum (A : Matrix n n ℝ) :
    λ_max(A) = sSup (spectrum ℝ A) := by
  -- This is just the definition of `λ_max`.
  rfl

/-- A Hermitian real matrix over a nonempty finite index type has nonempty real
spectrum. -/
theorem realSpectrum_nonempty [Nonempty n] (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    (spectrum ℝ A).Nonempty := by
  -- Rewrite the spectrum as the finite set of Hermitian eigenvalues.
  simpa [hA.spectrum_real_eq_range_eigenvalues] using Set.range_nonempty hA.eigenvalues

/-- For a Hermitian real matrix on a nonempty index type, `λ_min(A)` belongs to the real spectrum. -/
theorem IsHermitian.lambdaMin_mem_spectrum [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    λ_min(A) ∈ spectrum ℝ A := by
  -- The infimum of a nonempty finite real spectrum is attained.
  rw [Matrix.lambdaMin_eq_sInf_spectrum]
  exact (Matrix.realSpectrum_nonempty A hA).csInf_mem A.finite_real_spectrum

/-- For a Hermitian real matrix on a nonempty index type, `λ_max(A)` belongs to the real spectrum. -/
theorem IsHermitian.lambdaMax_mem_spectrum [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    λ_max(A) ∈ spectrum ℝ A := by
  -- The supremum of a nonempty finite real spectrum is attained.
  rw [Matrix.lambdaMax_eq_sSup_spectrum]
  exact (Matrix.realSpectrum_nonempty A hA).csSup_mem A.finite_real_spectrum

/-- For a symmetric real matrix on a nonempty index type, `λ_min(A)` is an eigenvalue
of the induced linear operator. -/
theorem IsHermitian.hasEigenvalue_lambdaMin [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) :
    HasEigenvalue A.toEuclideanLin (λ_min(A)) := by
  -- Transport the spectral membership statement to the Euclidean operator.
  rw [Module.End.hasEigenvalue_iff_mem_spectrum]
  rw [Matrix.toEuclideanLin, Matrix.spectrum_toLpLin 2]
  exact hA.lambdaMin_mem_spectrum

/-- A real Hermitian matrix on a finite nonempty index type has a unit eigenvector
of its induced Euclidean operator at the infimum of its real spectrum. The quadratic
form takes the same value at that vector. -/
theorem IsHermitian.exists_unit_eigenvector_lambdaMin [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ f : EuclideanSpace ℝ n,
      ‖f‖ = 1 ∧
      inner ℝ (A.toEuclideanLin f) f = λ_min(A) ∧
      A.toEuclideanLin f = λ_min(A) • f := by
  obtain ⟨v, hv⟩ := hA.hasEigenvalue_lambdaMin.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv.2
  have hv_apply : A.toEuclideanLin v = λ_min(A) • v := hv.apply_eq_smul
  let f : EuclideanSpace ℝ n := NormedSpace.normalize v
  have hf_norm : ‖f‖ = 1 := by
    simpa [f] using NormedSpace.norm_normalize hv_ne
  have hf_eig : A.toEuclideanLin f = λ_min(A) • f := by
    calc
      A.toEuclideanLin f = A.toEuclideanLin (NormedSpace.normalize v) := by rfl
      _ = A.toEuclideanLin (‖v‖⁻¹ • v) := by rfl
      _ = ‖v‖⁻¹ • A.toEuclideanLin v := by rw [LinearMap.map_smul]
      _ = ‖v‖⁻¹ • (λ_min(A) • v) := by rw [hv_apply]
      _ = λ_min(A) • f := by
        simp [f, NormedSpace.normalize, smul_smul, mul_comm]
  refine ⟨f, hf_norm, ?_, hf_eig⟩
  calc
    inner ℝ (A.toEuclideanLin f) f = inner ℝ (λ_min(A) • f) f := by rw [hf_eig]
    _ = λ_min(A) * (‖f‖ * ‖f‖) := by rw [real_inner_smul_self_left]
    _ = λ_min(A) := by simp [hf_norm]

/-- For a symmetric real matrix on a nonempty index type, `λ_max(A)` is an eigenvalue
of the induced linear operator. -/
theorem IsHermitian.hasEigenvalue_lambdaMax [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) :
    HasEigenvalue A.toEuclideanLin (λ_max(A)) := by
  -- Transport the spectral membership statement to the Euclidean operator.
  rw [Module.End.hasEigenvalue_iff_mem_spectrum]
  rw [Matrix.toEuclideanLin, Matrix.spectrum_toLpLin 2]
  exact hA.lambdaMax_mem_spectrum

/-- Every eigenvalue of a Hermitian real matrix lies in
the closed interval `[λ_min(A), λ_max(A)]`. -/
theorem IsHermitian.eigenvalues_mem_Icc_spectralExtrema [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    λ_min(A) ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ λ_max(A) := by
  have hmem : hA.eigenvalues i ∈ spectrum ℝ A := hA.eigenvalues_mem_spectrum_real i
  constructor
  · -- The spectral infimum is a lower bound for every eigenvalue.
    simpa [Matrix.lambdaMin_eq_sInf_spectrum] using csInf_le A.finite_real_spectrum.bddBelow hmem
  · -- The spectral supremum is an upper bound for every eigenvalue.
    simpa [Matrix.lambdaMax_eq_sSup_spectrum] using le_csSup A.finite_real_spectrum.bddAbove hmem

/-- In the orthonormal eigenbasis of a Hermitian
matrix, applying `A` scales the `i`-th coordinate by the `i`-th eigenvalue. -/
theorem IsHermitian.repr_toEuclideanLin_apply
    {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ n) (i : n) :
    (hA.eigenvectorBasis.repr (A.toEuclideanLin x)) i =
      hA.eigenvalues i * (hA.eigenvectorBasis.repr x i) := by
  have hsymm : A.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have heig :
      A.toEuclideanLin (hA.eigenvectorBasis i) =
        hA.eigenvalues i • hA.eigenvectorBasis i := by
    ext j
    exact congrFun (hA.mulVec_eigenvectorBasis i) j
  -- Move `A` onto the eigenvector basis element, then use the eigenvector equation.
  calc
    (hA.eigenvectorBasis.repr (A.toEuclideanLin x)) i
        = inner ℝ (hA.eigenvectorBasis i) (A.toEuclideanLin x) := by
            rw [OrthonormalBasis.repr_apply_apply]
    _ = inner ℝ (A.toEuclideanLin (hA.eigenvectorBasis i)) x := by
          symm
          exact hsymm (hA.eigenvectorBasis i) x
    _ = inner ℝ (hA.eigenvalues i • hA.eigenvectorBasis i) x := by rw [heig]
    _ = hA.eigenvalues i * (hA.eigenvectorBasis.repr x i) := by
          rw [OrthonormalBasis.repr_apply_apply, real_inner_smul_left]

/-- The quadratic form of a Hermitian real matrix is
the eigenvalue-weighted sum of squared coordinates in an orthonormal
eigenbasis. -/
theorem IsHermitian.inner_toEuclideanLin_eq_sum_eigenvalues
    {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ n) :
    inner ℝ (A.toEuclideanLin x) x =
      ∑ i, hA.eigenvalues i * (hA.eigenvectorBasis.repr x i) ^ 2 := by
  -- Expand the quadratic form in the orthonormal eigenbasis and collapse cross terms.
  calc
    inner ℝ (A.toEuclideanLin x) x =
        ∑ i,
          inner ℝ (A.toEuclideanLin x) (hA.eigenvectorBasis i) *
            inner ℝ (hA.eigenvectorBasis i) x := by
          symm
          simpa using hA.eigenvectorBasis.sum_inner_mul_inner (A.toEuclideanLin x) x
    _ =
        ∑ i,
          (hA.eigenvalues i * (hA.eigenvectorBasis.repr x i)) *
            (hA.eigenvectorBasis.repr x i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hcoord :
              inner ℝ (hA.eigenvectorBasis i) (A.toEuclideanLin x) =
                hA.eigenvalues i * (hA.eigenvectorBasis.repr x i) := by
            calc
              inner ℝ (hA.eigenvectorBasis i) (A.toEuclideanLin x)
                  = (hA.eigenvectorBasis.repr (A.toEuclideanLin x)) i := by
                      rw [OrthonormalBasis.repr_apply_apply]
              _ = hA.eigenvalues i * (hA.eigenvectorBasis.repr x i) :=
                    hA.repr_toEuclideanLin_apply x i
          rw [real_inner_comm, hcoord, OrthonormalBasis.repr_apply_apply]
    _ = ∑ i, hA.eigenvalues i * (hA.eigenvectorBasis.repr x i) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          ring

/-- A positive-definite real matrix on a nonempty index type has strictly positive `λ_min(A)`. -/
theorem lambdaMin_pos_of_posDef [Nonempty n] (A : Matrix n n ℝ) (hA : A.PosDef) :
    0 < λ_min(A) := by
  -- The spectral infimum is realized by a strictly positive eigenvalue.
  have hmem : λ_min(A) ∈ spectrum ℝ A := hA.isHermitian.lambdaMin_mem_spectrum
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
  rcases hmem with ⟨i, hi⟩
  rw [← hi]
  exact hA.eigenvalues_pos i

/-- For a positive-definite real matrix on a nonempty index type,
the spectral infimum is nonnegative. -/
theorem spectralInf_nonneg_of_posDef [Nonempty n] (A : Matrix n n ℝ) (hA : A.PosDef) :
    0 ≤ sInf (spectrum ℝ A) := by
  rw [← Matrix.lambdaMin_eq_sInf_spectrum]
  exact (lambdaMin_pos_of_posDef A hA).le

/-- A positive-definite real matrix on a nonempty index type has strictly positive `λ_max(A)`. -/
theorem lambdaMax_pos_of_posDef [Nonempty n] (A : Matrix n n ℝ) (hA : A.PosDef) :
    0 < λ_max(A) := by
  -- The spectral supremum is realized by a strictly positive eigenvalue.
  have hmem : λ_max(A) ∈ spectrum ℝ A := hA.isHermitian.lambdaMax_mem_spectrum
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
  rcases hmem with ⟨i, hi⟩
  rw [← hi]
  exact hA.eigenvalues_pos i

/-- For a positive-definite real matrix on a nonempty index type,
the spectral supremum is nonnegative. -/
theorem spectralSup_nonneg_of_posDef [Nonempty n] (A : Matrix n n ℝ) (hA : A.PosDef) :
    0 ≤ sSup (spectrum ℝ A) := by
  rw [← Matrix.lambdaMax_eq_sSup_spectrum]
  exact (lambdaMax_pos_of_posDef A hA).le

/-- Subtracting `λ_min(A) • 1` from a positive-definite real matrix with nonempty index
type leaves a positive-semidefinite matrix. -/
theorem spectralLowerShift_posSemidef [Nonempty n] (A : Matrix n n ℝ) (hA : A.PosDef) :
    (A - λ_min(A) • (1 : Matrix n n ℝ)).PosSemidef := by
  have hshiftHerm :
      (A - λ_min(A) • (1 : Matrix n n ℝ)).IsHermitian := by
    -- Hermitian symmetry is preserved under subtracting a real scalar multiple of the identity.
    simpa using hA.isHermitian.sub
      ((Matrix.isHermitian_one : (1 : Matrix n n ℝ).IsHermitian).smul (IsSelfAdjoint.all _))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hshiftHerm ?_
  intro x
  let f : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hnorm :
      ∑ i, (hA.isHermitian.eigenvectorBasis.repr f i) ^ 2 = ‖f‖ ^ 2 := by
    -- Parseval identifies the squared norm with the sum of squared coordinates.
    simpa only [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
      hA.isHermitian.eigenvectorBasis.sum_sq_norm_inner_right f
  have hdecomp :
      inner ℝ ((A - λ_min(A) • (1 : Matrix n n ℝ)).toEuclideanLin f) f =
        ∑ i,
          (hA.isHermitian.eigenvalues i - λ_min(A)) *
            (hA.isHermitian.eigenvectorBasis.repr f i) ^ 2 := by
    -- Rewrite the shifted quadratic form in the eigenbasis of `A`.
    calc
      inner ℝ ((A - λ_min(A) • (1 : Matrix n n ℝ)).toEuclideanLin f) f
          = inner ℝ (A.toEuclideanLin f - λ_min(A) • f) f := by
              rw [lowerShift_toEuclideanLin_apply]
      _ = inner ℝ (A.toEuclideanLin f) f - λ_min(A) * ‖f‖ ^ 2 := by
            rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      _ = ∑ i,
            hA.isHermitian.eigenvalues i *
              (hA.isHermitian.eigenvectorBasis.repr f i) ^ 2
            - λ_min(A) * ‖f‖ ^ 2 := by
              rw [hA.isHermitian.inner_toEuclideanLin_eq_sum_eigenvalues]
      _ = ∑ i,
            hA.isHermitian.eigenvalues i *
              (hA.isHermitian.eigenvectorBasis.repr f i) ^ 2
            - λ_min(A) *
              ∑ i, (hA.isHermitian.eigenvectorBasis.repr f i) ^ 2 := by
              rw [← hnorm]
      _ = ∑ i,
            (hA.isHermitian.eigenvalues i - λ_min(A)) *
              (hA.isHermitian.eigenvectorBasis.repr f i) ^ 2 := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl ?_
              intro i hi
              ring
  have hnonneg :
      0 ≤
        ∑ i,
          (hA.isHermitian.eigenvalues i - λ_min(A)) *
            (hA.isHermitian.eigenvectorBasis.repr f i) ^ 2 := by
    -- Each coefficient is nonnegative because `λ_min(A)` is the smallest eigenvalue.
    refine Finset.sum_nonneg ?_
    intro i hi
    exact mul_nonneg
      (sub_nonneg.mpr (hA.isHermitian.eigenvalues_mem_Icc_spectralExtrema i).1)
      (sq_nonneg _)
  have hinner_nonneg :
      0 ≤ inner ℝ ((A - λ_min(A) • (1 : Matrix n n ℝ)).toEuclideanLin f) f := by
    rw [hdecomp]
    exact hnonneg
  -- Return to the matrix quadratic form surface.
  rw [real_inner_comm] at hinner_nonneg
  rw [dotProduct_comm]
  simpa only [f, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    EuclideanSpace.inner_toLp_toLp] using hinner_nonneg

/-- Subtracting a positive-definite real matrix with nonempty index type from
`λ_max(A) • 1` leaves a positive-semidefinite matrix. -/
theorem spectralUpperShift_posSemidef [Nonempty n] (A : Matrix n n ℝ) (hA : A.PosDef) :
    (λ_max(A) • (1 : Matrix n n ℝ) - A).PosSemidef := by
  have hshiftHerm :
      (λ_max(A) • (1 : Matrix n n ℝ) - A).IsHermitian := by
    -- Hermitian symmetry is preserved under subtracting from a scalar multiple
    -- of the identity.
    simpa using
      ((Matrix.isHermitian_one : (1 : Matrix n n ℝ).IsHermitian).smul (IsSelfAdjoint.all _)).sub
        hA.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hshiftHerm ?_
  intro x
  let f : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hnorm :
      ∑ i, (hA.isHermitian.eigenvectorBasis.repr f i) ^ 2 = ‖f‖ ^ 2 := by
    -- Parseval identifies the squared norm with the sum of squared coordinates.
    simpa only [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
      hA.isHermitian.eigenvectorBasis.sum_sq_norm_inner_right f
  have hdecomp :
      inner ℝ ((λ_max(A) • (1 : Matrix n n ℝ) - A).toEuclideanLin f) f =
        ∑ i,
          (λ_max(A) - hA.isHermitian.eigenvalues i) *
            (hA.isHermitian.eigenvectorBasis.repr f i) ^ 2 := by
    -- Rewrite the shifted quadratic form in the eigenbasis of `A`.
    calc
      inner ℝ ((λ_max(A) • (1 : Matrix n n ℝ) - A).toEuclideanLin f) f
          = inner ℝ (λ_max(A) • f - A.toEuclideanLin f) f := by
              rw [upperShift_toEuclideanLin_apply]
      _ = λ_max(A) * ‖f‖ ^ 2 - inner ℝ (A.toEuclideanLin f) f := by
            rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      _ = λ_max(A) * ‖f‖ ^ 2
            - ∑ i,
                hA.isHermitian.eigenvalues i *
                  (hA.isHermitian.eigenvectorBasis.repr f i) ^ 2 := by
              rw [hA.isHermitian.inner_toEuclideanLin_eq_sum_eigenvalues]
      _ = λ_max(A) *
            ∑ i, (hA.isHermitian.eigenvectorBasis.repr f i) ^ 2
            - ∑ i,
                hA.isHermitian.eigenvalues i *
                  (hA.isHermitian.eigenvectorBasis.repr f i) ^ 2 := by
              rw [← hnorm]
      _ = ∑ i,
            (λ_max(A) - hA.isHermitian.eigenvalues i) *
              (hA.isHermitian.eigenvectorBasis.repr f i) ^ 2 := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl ?_
              intro i hi
              ring
  have hnonneg :
      0 ≤
        ∑ i,
          (λ_max(A) - hA.isHermitian.eigenvalues i) *
            (hA.isHermitian.eigenvectorBasis.repr f i) ^ 2 := by
    -- Each coefficient is nonnegative because `λ_max(A)` is the largest eigenvalue.
    refine Finset.sum_nonneg ?_
    intro i hi
    exact mul_nonneg
      (sub_nonneg.mpr (hA.isHermitian.eigenvalues_mem_Icc_spectralExtrema i).2)
      (sq_nonneg _)
  have hinner_nonneg :
      0 ≤ inner ℝ ((λ_max(A) • (1 : Matrix n n ℝ) - A).toEuclideanLin f) f := by
    rw [hdecomp]
    exact hnonneg
  -- Return to the matrix quadratic form surface.
  rw [real_inner_comm] at hinner_nonneg
  rw [dotProduct_comm]
  simpa only [f, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    EuclideanSpace.inner_toLp_toLp] using hinner_nonneg

/-- For a positive-definite real matrix on a nonempty index type, `λ_min(A)` gives the lower
quadratic-form bound. -/
theorem lambdaMin_mul_normSq_le_inner_toEuclideanLin [Nonempty n]
    (A : Matrix n n ℝ) (hA : A.PosDef) (f : EuclideanSpace ℝ n) :
    λ_min(A) * ‖f‖ ^ 2 ≤ inner ℝ (A.toEuclideanLin f) f := by
  -- Apply the generic lower bound to the lower spectral shift.
  exact Matrix.inner_toEuclideanLin_ge_normSq_of_sub_posSemidef A (λ_min(A))
    (Matrix.spectralLowerShift_posSemidef A hA) f

/-- For a positive-definite real matrix on a nonempty index type, `λ_max(A)` gives the upper
quadratic-form bound. -/
theorem inner_toEuclideanLin_le_lambdaMax_mul_normSq [Nonempty n]
    (A : Matrix n n ℝ) (hA : A.PosDef) (f : EuclideanSpace ℝ n) :
    inner ℝ (A.toEuclideanLin f) f ≤ λ_max(A) * ‖f‖ ^ 2 := by
  -- Apply the generic upper bound to the upper spectral shift.
  exact Matrix.inner_toEuclideanLin_le_normSq_of_sub_posSemidef A (λ_max(A))
    (Matrix.spectralUpperShift_posSemidef A hA) f

end Matrix

/-- A scalar is the least eigenvalue of a positive-definite real matrix exactly when
it is attained and bounds each eigenvalue from below. -/
theorem isLeast_posDefEigenvalues_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (lambdaMin : ℝ) :
    IsLeast (Set.range (hA.isHermitian.eigenvalues)) lambdaMin ↔
      (∃ i, hA.isHermitian.eigenvalues i = lambdaMin) ∧
        ∀ i, lambdaMin ≤ hA.isHermitian.eigenvalues i := by
  constructor
  · intro hLeast
    -- Unpack the extremal witness from the range presentation.
    refine ⟨?_, ?_⟩
    · rcases hLeast.1 with ⟨i, hi⟩
      exact ⟨i, hi⟩
    · intro i
      exact hLeast.2 ⟨i, rfl⟩
  · rintro ⟨⟨i, hi⟩, hLower⟩
    -- Repackage the witness and the pointwise lower bound into `IsLeast`.
    refine ⟨?_, ?_⟩
    · exact ⟨i, hi⟩
    · rintro _ ⟨j, rfl⟩
      exact hLower j

/-- A scalar is the greatest eigenvalue of a positive-definite real matrix exactly when
it is attained and bounds each eigenvalue from above. -/
theorem isGreatest_posDefEigenvalues_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (lambdaMax : ℝ) :
    IsGreatest (Set.range (hA.isHermitian.eigenvalues)) lambdaMax ↔
      (∃ i, hA.isHermitian.eigenvalues i = lambdaMax) ∧
        ∀ i, hA.isHermitian.eigenvalues i ≤ lambdaMax := by
  constructor
  · intro hGreatest
    -- Unpack the extremal witness from the range presentation.
    refine ⟨?_, ?_⟩
    · rcases hGreatest.1 with ⟨i, hi⟩
      exact ⟨i, hi⟩
    · intro i
      exact hGreatest.2 ⟨i, rfl⟩
  · rintro ⟨⟨i, hi⟩, hUpper⟩
    -- Repackage the witness and the pointwise upper bound into `IsGreatest`.
    refine ⟨?_, ?_⟩
    · exact ⟨i, hi⟩
    · rintro _ ⟨j, rfl⟩
      exact hUpper j

/-- The least eigenvalue of a positive-definite real matrix bounds its Rayleigh
quotient from below at every nonzero Euclidean vector. -/
lemma leastPosDefEigenvalue_le_euclideanRayleighQuotient {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (lambdaMin : ℝ)
    (hLambdaMin : IsLeast (Set.range (hA.isHermitian.eigenvalues)) lambdaMin) :
    ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 →
      lambdaMin ≤ inner ℝ (A.toEuclideanLin u) u / ‖u‖ ^ 2 := by
  intro u hu
  obtain ⟨i, _⟩ := hLambdaMin.1
  have hFin : Nonempty (Fin n) := ⟨i⟩
  have hSpectrum : IsLeast (spectrum ℝ A) lambdaMin := by
    rwa [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
  have hEq : Matrix.lambdaMin A = lambdaMin := by
    rw [Matrix.lambdaMin_eq_sInf_spectrum, hSpectrum.csInf_eq]
  have hBound := @Matrix.lambdaMin_mul_normSq_le_inner_toEuclideanLin (Fin n) _ _ hFin A hA u
  rw [hEq] at hBound
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hu) 2)).2 hBound

/-- The greatest eigenvalue of a positive-definite real matrix bounds its Rayleigh
quotient from above at every nonzero Euclidean vector. -/
lemma Matrix.rayleighQuotient_le_greatestPosDefEigenvalue {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (lambdaMax : ℝ)
    (hLambdaMax : IsGreatest (Set.range (hA.isHermitian.eigenvalues)) lambdaMax) :
    ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 →
      inner ℝ (A.toEuclideanLin u) u / ‖u‖ ^ 2 ≤ lambdaMax := by
  intro u hu
  obtain ⟨i, _⟩ := hLambdaMax.1
  have hFin : Nonempty (Fin n) := ⟨i⟩
  have hSpectrum : IsGreatest (spectrum ℝ A) lambdaMax := by
    rwa [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
  have hEq : Matrix.lambdaMax A = lambdaMax := by
    rw [Matrix.lambdaMax_eq_sSup_spectrum, hSpectrum.csSup_eq]
  have hBound := @Matrix.inner_toEuclideanLin_le_lambdaMax_mul_normSq (Fin n) _ _ hFin A hA u
  rw [hEq] at hBound
  exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hu) 2)).2 hBound

namespace Matrix.PosDef

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ)
variable {lambdaMax lambdaMin : ℝ}

/-- The attained least and greatest eigenvalues of a real positive-definite matrix are positive
and ordered. -/
theorem eigenvalue_endpoints_pos_le
    (hG : G.PosDef)
    (hLambdaMax : IsGreatest (Set.range (hG.isHermitian.eigenvalues)) lambdaMax)
    (hLambdaMin : IsLeast (Set.range (hG.isHermitian.eigenvalues)) lambdaMin) :
    0 < lambdaMin ∧ 0 < lambdaMax ∧ lambdaMin ≤ lambdaMax := by
  obtain ⟨iMin, hiMin⟩ := hLambdaMin.1
  obtain ⟨iMax, hiMax⟩ := hLambdaMax.1
  exact ⟨hiMin ▸ hG.eigenvalues_pos iMin, hiMax ▸ hG.eigenvalues_pos iMax,
    hLambdaMin.2 hLambdaMax.1⟩

/-- The eigenvalue range of a positive-definite real matrix on a nonempty finite index type
attains its greatest and least values. -/
theorem exists_eigenvalue_endpoints
    (hG : G.PosDef) (hNonempty : Nonempty ι) :
    ∃ lambdaMax lambdaMin,
      IsGreatest (Set.range (hG.isHermitian.eigenvalues)) lambdaMax ∧
      IsLeast (Set.range (hG.isHermitian.eigenvalues)) lambdaMin := by
  classical
  let s : Set ℝ := Set.range (hG.isHermitian.eigenvalues)
  have hFinite : s.Finite := by
    simpa [s] using (Set.finite_range (hG.isHermitian.eigenvalues))
  have hCompact : IsCompact s := hFinite.isCompact
  obtain ⟨i⟩ := hNonempty
  have hRangeNonempty : s.Nonempty := ⟨hG.isHermitian.eigenvalues i, Set.mem_range_self i⟩
  -- Compactness upgrades the finite spectral range to actual least and greatest endpoints.
  obtain ⟨lambdaMax, hLambdaMax⟩ := hCompact.exists_isGreatest hRangeNonempty
  obtain ⟨lambdaMin, hLambdaMin⟩ := hCompact.exists_isLeast hRangeNonempty
  exact ⟨lambdaMax, lambdaMin, hLambdaMax, hLambdaMin⟩

end Matrix.PosDef
