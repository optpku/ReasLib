/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Optimization.Applications.Tikhonov.Quadratic
public import ReasLib.Analysis.Matrix.QuadraticAffine
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Ring

/-!
# Tikhonov-regularized least squares

For a real matrix `K`, data vector `d`, and real weight `α`, this module
expresses `‖Kf - d‖² / 2 + α ‖f‖² / 2` as a quadratic-affine function
of `f`. Its symmetric quadratic coefficient is `Kᵀ K + α I`, its
linear coefficient is `-Kᵀ d`, and its constant is `‖d‖² / 2`.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 9.
-/

public section

noncomputable section

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The regularized least-squares objective for a real matrix `K`, datum `d`,
and weight `α` is the quadratic Tikhonov functional with the matrix-induced
continuous linear map and half the identity as penalty operator. -/
abbrev regularizedLeastSquaresObjective
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ) :
    EuclideanSpace ℝ n → ℝ :=
  K.toEuclideanLin.toContinuousLinearMap.tikhonovFunctional
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)) d α

/-- At a parameter vector `f`, the regularized least-squares objective is half
the squared residual norm plus `α / 2` times the squared parameter norm. -/
@[simp] theorem regularizedLeastSquaresObjective_apply
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ) (f : EuclideanSpace ℝ n) :
    K.regularizedLeastSquaresObjective d α f =
      ‖K.toEuclideanLin f - d‖ ^ 2 / 2 + (α / 2) * ‖f‖ ^ 2 := by
  rw [regularizedLeastSquaresObjective, ContinuousLinearMap.tikhonovFunctional_def]
  change ‖K.toEuclideanLin f - d‖ ^ 2 / 2 + α * inner ℝ ((1 / 2 : ℝ) • f) f =
    ‖K.toEuclideanLin f - d‖ ^ 2 / 2 + (α / 2) * ‖f‖ ^ 2
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring_nf

variable [DecidableEq m]

/-- For a finite real matrix `K`, datum `d`, and any real weight `α`, the
regularized least-squares objective has constant term `‖d‖ ^ 2 / 2`, linear
coefficient `-Kᵀ d`, and quadratic coefficient matrix `Kᵀ K + α I`. -/
theorem regularizedLeastSquaresObjective_eq_quadraticAffine
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ) :
    K.regularizedLeastSquaresObjective d α =
      quadratic_affine_function_on_lp 2 (K.transpose * K + α • (1 : Matrix n n ℝ))
        (-K.transpose.toEuclideanLin d).ofLp (‖d‖ ^ 2 / 2) := by
  funext f
  have hAdj : K.transpose.toEuclideanLin = LinearMap.adjoint K.toEuclideanLin := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (toEuclideanLin_conjTranspose_eq_adjoint K)
  -- Move the forward action across the inner product in the mixed and Gramian terms.
  have hTranspose (y : EuclideanSpace ℝ m) :
      inner ℝ (K.toEuclideanLin f) y = inner ℝ (K.transpose.toEuclideanLin y) f := by
    rw [hAdj, LinearMap.adjoint_inner_left, real_inner_comm y]
  have hGram : (K.transpose * K).toEuclideanLin f =
      K.transpose.toEuclideanLin (K.toEuclideanLin f) := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  -- Combine the Gramian and identity actions before evaluating their inner product.
  have hShift : (K.transpose * K + α • (1 : Matrix n n ℝ)).toEuclideanLin f =
      (K.transpose * K).toEuclideanLin f + α • f := by
    simp only [toEuclideanLin, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, toLpLin_one, LinearMap.id_apply]
  -- Expand the residual norm and collect the constant, linear, and quadratic terms.
  rw [regularizedLeastSquaresObjective_apply, quadraticAffine_apply, norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq (K.toEuclideanLin f), hTranspose, hTranspose, ← hGram,
    ← real_inner_self_eq_norm_sq f, hShift, inner_add_left, real_inner_smul_left, inner_neg_left]
  ring

/-- The regularized least-squares objective for a finite real matrix is
quadratic-affine for every real regularization weight, with symmetric matrix
`Kᵀ K + α I`. -/
theorem isQuadraticAffine_regularizedLeastSquaresObjective
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ) :
    IsQuadraticAffine (K.regularizedLeastSquaresObjective d α) := by
  have hGram : (K.transpose * K).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_transpose]
  rw [isQuadraticAffine_iff]
  exact ⟨‖d‖ ^ 2 / 2, -K.transpose.toEuclideanLin d,
    K.transpose * K + α • (1 : Matrix n n ℝ),
    hGram.add ((isSymm_one : (1 : Matrix n n ℝ).IsSymm).smul α),
    regularizedLeastSquaresObjective_eq_quadraticAffine K d α⟩

end Matrix
