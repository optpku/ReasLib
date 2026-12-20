/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Positive
import ReasLib.Analysis.Matrix.EuclideanAction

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

namespace Matrix

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- A positive-semidefinite real matrix induces a nonnegative quadratic form on
Euclidean vectors. -/
theorem inner_toEuclideanLin_nonneg_of_posSemidef
    (A : Matrix n n ℝ) (hA : A.PosSemidef) (f : EuclideanSpace ℝ n) :
    0 ≤ inner ℝ (A.toEuclideanLin f) f := by
  -- Reuse the positive-operator characterization of positive semidefinite matrices.
  exact (Matrix.isPositive_toEuclideanLin_iff.mpr hA).inner_nonneg_left f

/-- A positive-definite real matrix has strictly positive Euclidean quadratic form
on every nonzero vector. -/
theorem PosDef.inner_toEuclideanLin_self_pos {A : Matrix n n ℝ} (hA : A.PosDef)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0) :
    0 < inner ℝ (A.toEuclideanLin x) x := by
  rw [real_inner_comm x (A.toEuclideanLin x), inner_toEuclideanLin_eq_dotProduct_mulVec]
  have hx' : x.ofLp ≠ 0 := by simpa using hx
  simpa using hA.dotProduct_mulVec_pos hx'

/-- If `A - c • 1` is positive semidefinite, the quadratic form of `A` is bounded below
by `c * ‖f‖ ^ 2` at each Euclidean vector `f`. -/
theorem inner_toEuclideanLin_ge_normSq_of_sub_posSemidef
    (A : Matrix n n ℝ) (c : ℝ)
    (hshift : (A - c • (1 : Matrix n n ℝ)).PosSemidef)
    (f : EuclideanSpace ℝ n) :
    c * ‖f‖ ^ 2 ≤ inner ℝ (A.toEuclideanLin f) f := by
  have hnonneg :
      0 ≤ inner ℝ ((A - c • (1 : Matrix n n ℝ)).toEuclideanLin f) f :=
    Matrix.inner_toEuclideanLin_nonneg_of_posSemidef _ hshift f
  -- Expand the shifted quadratic form and rearrange.
  rw [lowerShift_toEuclideanLin_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- If `c • 1 - A` is positive semidefinite, the quadratic form of `A` is bounded above
by `c * ‖f‖ ^ 2` at each Euclidean vector `f`. -/
theorem inner_toEuclideanLin_le_normSq_of_sub_posSemidef
    (A : Matrix n n ℝ) (c : ℝ)
    (hshift : (c • (1 : Matrix n n ℝ) - A).PosSemidef)
    (f : EuclideanSpace ℝ n) :
    inner ℝ (A.toEuclideanLin f) f ≤ c * ‖f‖ ^ 2 := by
  have hnonneg :
      0 ≤ inner ℝ ((c • (1 : Matrix n n ℝ) - A).toEuclideanLin f) f :=
    Matrix.inner_toEuclideanLin_nonneg_of_posSemidef _ hshift f
  -- Expand the shifted quadratic form and rearrange.
  rw [upperShift_toEuclideanLin_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hnonneg
  exact sub_nonneg.mp hnonneg

end Matrix
