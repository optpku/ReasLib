/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

/-!
# Operator norms and quadratic forms of positive matrices

For a positive semidefinite real matrix on a nontrivial Euclidean space, the
Euclidean operator norm is the largest eigenvalue. This yields an operator-norm
criterion for positive semidefinite Hessian matrices. Semidefinite comparisons
with scalar multiples of the identity also give lower and upper bounds on the
Euclidean quadratic form.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 5.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 6.
* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 2.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator MatrixOrder

variable {n : ℕ}

/-- For a Hermitian positive semidefinite real square matrix of positive dimension, bounding
its L2 operator norm by `L` is equivalent to bounding its largest decreasing eigenvalue by `L`. -/
lemma Matrix.nnnorm_le_iff_topEigenvalue_le_of_posSemidef
    {A : Matrix (Fin n) (Fin n) ℝ} {L : NNReal} (hn : 0 < n) (hAherm : A.IsHermitian)
    (hApos : A.PosSemidef) :
    ‖A‖₊ ≤ L ↔ hAherm.eigenvalues₀ ⟨0, by simpa using hn⟩ ≤ (L : ℝ) := by
  let i0 : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using hn⟩
  have hnormEq : ‖A‖ = hAherm.eigenvalues₀ i0 := by
    have hpositive : A.toEuclideanLin.IsPositive := (Matrix.isPositive_toEuclideanLin_iff).2 hApos
    have hk : 0 < Fintype.card (Fin n) := by
      simpa [finrank_euclideanSpace] using hn
    have hi0Eq : (⟨0, hk⟩ : Fin (Fintype.card (Fin n))) = i0 := by
      ext
      rfl
    have hsymmEq :
        hpositive.isSymmetric = Matrix.isSymmetric_toEuclideanLin_iff.mpr hAherm := by
      apply Subsingleton.elim
    calc
      ‖A‖ = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ := by
        rw [Matrix.cstar_norm_def]
      _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
        rfl
      _ = hpositive.isSymmetric.eigenvalues finrank_euclideanSpace ⟨0, hk⟩ := by
        exact hpositive.norm_eq_eigenvalues_zero finrank_euclideanSpace hk
      _ = hAherm.eigenvalues₀ i0 := by
        rw [hi0Eq, Matrix.IsHermitian.eigenvalues₀, hsymmEq]
  constructor
  · intro hnorm
    rw [← hnormEq]
    exact NNReal.coe_le_coe.mp hnorm
  · intro htop
    exact NNReal.coe_le_coe.mpr (hnormEq.trans_le htop)

/-- For a Hermitian positive semidefinite real square matrix of positive dimension, the
nonnegative operator norm bound is equivalent to the top ordered eigenvalue bound. -/
lemma hessianMatrix_nnnorm_le_iff_topEigenvalue_le
    {A : Matrix (Fin n) (Fin n) ℝ} {L : NNReal} (hn : 0 < n) (hAherm : A.IsHermitian)
    (hApos : A.PosSemidef) :
    ‖A‖₊ ≤ L ↔ hAherm.eigenvalues₀ ⟨0, by simpa using hn⟩ ≤ (L : ℝ) := by
  exact Matrix.nnnorm_le_iff_topEigenvalue_le_of_posSemidef hn hAherm hApos

/-- The Euclidean operator norm of a positive semidefinite real matrix on a nonempty
finite index type belongs to its real spectrum. -/
theorem Matrix.l2_opNorm_mem_spectrum_of_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : 0 ≤ A) : ‖A‖ ∈ spectrum ℝ A := by
  obtain ⟨x, hx, hx_norm⟩ :=
    (IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum
      (𝕜 := ℝ) A (IsSelfAdjoint.of_nonneg hA)).1
  have hx_nonneg : 0 ≤ x := spectrum_nonneg_of_nonneg hA hx
  change ‖x‖ = ‖A‖ at hx_norm
  rwa [← hx_norm, Real.norm_eq_abs, abs_of_nonneg hx_nonneg]

/-- For a positive semidefinite real matrix on a nonempty finite index type, its
Euclidean operator norm is the greatest point of its real spectrum. -/
theorem Matrix.isGreatest_spectrum_l2_opNorm_of_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : 0 ≤ A) : IsGreatest (spectrum ℝ A) ‖A‖ := by
  refine ⟨A.l2_opNorm_mem_spectrum_of_nonneg hA, ?_⟩
  intro x hx
  exact (Real.le_norm_self x).trans (spectrum.norm_le_norm_of_mem hx)
