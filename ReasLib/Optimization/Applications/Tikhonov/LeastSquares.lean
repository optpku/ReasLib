/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Applications.Tikhonov.Quadratic
public import ReasLib.Analysis.Matrix.QuadraticAffine
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Optimization.Duality.FeasibleSet
import ReasLib.Analysis.InnerProductSpace.OrthantProjection
import ReasLib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tikhonov-regularized least squares

For a real matrix `K`, data vector `d`, and real weight `α`, this module
expresses `‖Kf - d‖² / 2 + α ‖f‖² / 2` as a quadratic-affine function
of `f`. Its symmetric quadratic coefficient is `Kᵀ K + α I`, its
linear coefficient is `-Kᵀ d`, and its constant is `‖d‖² / 2`. For a
positive weight the objective has a unique minimum on the nonnegative orthant.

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

/-- A matrix Tikhonov minimizer with half the identity as penalty operator is a point
of `s` minimizing half the squared residual plus `α / 2` times the squared norm. -/
theorem isTikhonovMinimizer_half_id_iff
    (K : Matrix m n ℝ)
    (s : Set (EuclideanSpace ℝ n))
    (d : EuclideanSpace ℝ m) (α : ℝ)
    (f : EuclideanSpace ℝ n) :
    ContinuousLinearMap.IsTikhonovMinimizer
      K.toEuclideanLin.toContinuousLinearMap
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n))
      s d α f ↔
      f ∈ s ∧
        IsMinOn
          (fun g : EuclideanSpace ℝ n ↦
            ‖Matrix.toEuclideanLin K g - d‖ ^ 2 / 2 + (α / 2) * ‖g‖ ^ 2)
          s f := by
  rw [ContinuousLinearMap.isTikhonovMinimizer_iff]
  have hObjective : K.regularizedLeastSquaresObjective d α =
      (fun g ↦ ‖K.toEuclideanLin g - d‖ ^ 2 / 2 + (α / 2) * ‖g‖ ^ 2) :=
    funext (regularizedLeastSquaresObjective_apply K d α)
  change f ∈ s ∧ IsMinOn (K.regularizedLeastSquaresObjective d α) s f ↔ _
  rw [hObjective]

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

/-- At positive regularization weight `α`, the half-scaled Tikhonov functional for
`K` and `d` attains its minimum at a unique vector in the nonnegative orthant. -/
theorem existsUnique_tikhonovMinimizer_nonnegative
    (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hα : 0 < α) :
    ∃! f : EuclideanSpace ℝ (Fin n),
      ContinuousLinearMap.IsTikhonovMinimizer
        K.toEuclideanLin.toContinuousLinearMap
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (dual_problem_feasible_set n) d α f := by
  let J : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun f ↦ ‖Matrix.toEuclideanLin K f - d‖ ^ 2 / 2 + (α / 2) * ‖f‖ ^ 2
  have hJ_cont : Continuous J := by
    -- The least-squares objective is a polynomial expression in continuous linear maps.
    fun_prop
  have hC_convex : Convex ℝ (dual_problem_feasible_set n) :=
    (NonnegativeOrthant.closedConvex_feasibleSet n).convex
  have hJ_strict_univ : StrictConvexOn ℝ Set.univ J := by
    -- Identify the residual objective with the affine quadratic of the shifted Gramian.
    have hJ_eq : J = K.regularizedLeastSquaresObjective d α :=
      funext (fun f ↦ (regularizedLeastSquaresObjective_apply K d α f).symm)
    rw [hJ_eq, regularizedLeastSquaresObjective_eq_quadraticAffine]
    exact strictConvexOn_quadraticObjective_of_posDef
      (K.transpose * K + α • (1 : Matrix (Fin n) (Fin n) ℝ))
      (-K.transpose.toEuclideanLin d) (‖d‖ ^ 2 / 2)
      (posDef_transpose_mul_self_add_smul_one K α hα)
  have hJ_strict : StrictConvexOn ℝ (dual_problem_feasible_set n) J :=
    hJ_strict_univ.subset (by intro f hf; simp) hC_convex
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ dual_problem_feasible_set n := by
    simp [mem_dual_problem_feasible_set]
  have hLower : ∀ f : EuclideanSpace ℝ (Fin n), (α / 2) * ‖f‖ ^ 2 ≤ J f := by
    intro f
    dsimp [J]
    nlinarith [sq_nonneg ‖Matrix.toEuclideanLin K f - d‖]
  let B : ℝ := |J 0| + 1
  let R : ℝ := max 1 (2 * B / α + 1)
  have hR_pos : 0 < R := by
    dsimp [R]
    linarith [le_max_left (1 : ℝ) (2 * B / α + 1)]
  have h0_ball : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 R := by
    simp [Metric.mem_closedBall, hR_pos.le]
  have hCompact :
      IsCompact (dual_problem_feasible_set n ∩ Metric.closedBall 0 R) := by
    have hClosed :
        IsClosed (dual_problem_feasible_set n ∩ Metric.closedBall 0 R) :=
      (NonnegativeOrthant.closedConvex_feasibleSet n).isClosed.inter Metric.isClosed_closedBall
    exact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset hClosed
        (by intro f hf; exact hf.2)
  obtain ⟨fStar, hfStar_mem, hfStar_min⟩ :=
    hCompact.exists_isMinOn ⟨0, ⟨h0_mem, h0_ball⟩⟩ hJ_cont.continuousOn
  have hfStar_feasible : fStar ∈ dual_problem_feasible_set n := hfStar_mem.1
  have hfStar_le_zero : J fStar ≤ J 0 := hfStar_min ⟨h0_mem, h0_ball⟩
  have hGlobalMin : IsMinOn J (dual_problem_feasible_set n) fStar := by
    intro f hf
    by_cases hfBall : f ∈ Metric.closedBall 0 R
    · exact hfStar_min ⟨hf, hfBall⟩
    · have hR_lt_norm : R < ‖f‖ := by
        have hfBall' : ¬ ‖f‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hfBall
        exact lt_of_not_ge hfBall'
      have hBig : 2 * B / α < ‖f‖ := by
        have hAux : 2 * B / α + 1 ≤ R := le_max_right (1 : ℝ) (2 * B / α + 1)
        linarith
      have hNorm_gt_one : 1 < ‖f‖ := by
        have hOne : 1 ≤ R := le_max_left (1 : ℝ) (2 * B / α + 1)
        linarith
      have hNorm_sq : ‖f‖ < ‖f‖ ^ 2 := by
        nlinarith
      have hPenaltyBig : B < (α / 2) * ‖f‖ ^ 2 := by
        have hBigSq : 2 * B / α < ‖f‖ ^ 2 := lt_trans hBig hNorm_sq
        have hBigMulSq : 2 * B < α * ‖f‖ ^ 2 := by
          have htmp : 2 * B < ‖f‖ ^ 2 * α := (div_lt_iff₀ hα).mp hBigSq
          simpa [mul_comm] using htmp
        nlinarith [hBigMulSq]
      have hZero_lt_B : J 0 < B := by
        dsimp [B]
        linarith [le_abs_self (J 0)]
      have hZero_lt_Jf : J 0 < J f := by
        exact lt_of_lt_of_le (lt_trans hZero_lt_B hPenaltyBig) (hLower f)
      exact hfStar_le_zero.trans hZero_lt_Jf.le
  refine ⟨fStar, ?_, ?_⟩
  · -- Repackage the explicit minimizer on the feasible set into the Tikhonov predicate.
    exact (isTikhonovMinimizer_half_id_iff K (dual_problem_feasible_set n) d α fStar).2 ⟨hfStar_feasible, hGlobalMin⟩
  · intro g hg
    have hg' := (isTikhonovMinimizer_half_id_iff K (dual_problem_feasible_set n) d α g).1 hg
    -- Strict convexity forces any two feasible minimizers to coincide.
    exact hJ_strict.eq_of_isMinOn hg'.2 hGlobalMin hg'.1 hfStar_feasible

end Matrix
