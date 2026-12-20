/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.GaussMarkov
public import ReasLib.Probability.LinearModelEstimation
public import ReasLib.Probability.Moments.CoordinateCovariance
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ReasLib.Probability.Moments.CovarianceMatrix
import ReasLib.Probability.Moments.SecondMomentMatrix

/-!
# Gauss–Markov estimation

In a linear observation model with centered, square-integrable noise, the mean squared error
of a left-inverse estimator is the trace of its noise covariance. For an injective design and
nonsingular noise covariance, the Gauss–Markov operator gives a best linear unbiased estimator.
-/

public section

noncomputable section

open scoped Matrix ProbabilityTheory
open LinearGaussian

namespace ProbabilityTheory.LinearModel

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v} [Fintype n] [DecidableEq n]
variable {m : Type w} [Fintype m] [DecidableEq m]

/-- A nonsingular covariance matrix of square-integrable noise is positive definite. -/
private lemma noiseCovariance_posDef
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {C_N : Matrix m m ℝ} {N : Ω → EuclideanSpace ℝ m}
    (hN_memLp : MeasureTheory.MemLp N 2 μ)
    (hN_cov : covarianceMatrix μ N = C_N)
    (hC_N : IsUnit C_N) :
    C_N.PosDef := by
  -- Upgrade the covariance matrix from semidefinite to definite by combining positivity
  -- of covariance with the assumed invertibility of `C_N`.
  have hpsd : (covarianceMatrix μ N).PosSemidef :=
    covarianceMatrix_posSemidef_of_memLp hN_memLp
  rw [hN_cov] at hpsd
  exact (hpsd.posDef_iff_isUnit).2 hC_N

/-- In the additive observation model with centered, square-integrable noise, the mean squared
error of a left-inverse coefficient `B` is `Matrix.trace (B * C_N * Bᵀ)`, where `C_N` is
the noise covariance. -/
lemma blueObjective_eq_trace_of_leftInverse
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {x : EuclideanSpace ℝ n} {K : Matrix m n ℝ} {C_N : Matrix m m ℝ}
    {N Z : Ω → EuclideanSpace ℝ m} (B : Matrix n m ℝ)
    (hBK : B * K = 1)
    (hN_memLp : MeasureTheory.MemLp N 2 μ)
    (hN_mean_zero : μ[N] = 0)
    (hN_cov : covarianceMatrix μ N = C_N)
    (h_model : Z = fun ω ↦ K.toEuclideanLin x + N ω) :
    blueObjective μ x (linearEstimator B Z) = Matrix.trace (B * C_N * Bᵀ) := by
  have hBN_memLp : MeasureTheory.MemLp (linearEstimator B N) 2 μ := by
    rw [show linearEstimator B N = fun ω ↦ B.toEuclideanLin (N ω) by
      funext ω
      rw [linearEstimator_apply]]
    exact hN_memLp.continuousLinearMap_comp B.toEuclideanLin.toContinuousLinearMap
  have hSignal :
      B.toEuclideanLin (K.toEuclideanLin x) = x := by
    calc
      B.toEuclideanLin (K.toEuclideanLin x) = (B * K).toEuclideanLin x := by
        exact Matrix.toEuclideanLin_mul_apply B K x
      _ = x := by
        rw [hBK, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hPointwise :
      (fun ω ↦ linearEstimator B Z ω - x) = linearEstimator B N := by
    -- Use the unbiasedness constraint `B * K = 1` to remove the deterministic signal term.
    funext ω
    rw [h_model, linearEstimator_apply, linearEstimator_apply]
    calc
      B.toEuclideanLin (K.toEuclideanLin x + N ω) - x
          = (B.toEuclideanLin (K.toEuclideanLin x) + B.toEuclideanLin (N ω)) - x := by
              simp
      _ = (x + B.toEuclideanLin (N ω)) - x := by rw [hSignal]
      _ = B.toEuclideanLin (N ω) := by simp
  have hNormPointwise :
      (fun ω ↦ ‖linearEstimator B Z ω - x‖ ^ 2) = fun ω ↦ ‖linearEstimator B N ω‖ ^ 2 := by
    funext ω
    have hPointwiseAt : linearEstimator B Z ω - x = linearEstimator B N ω := by
      simpa using congrArg (fun f : Ω → EuclideanSpace ℝ n ↦ f ω) hPointwise
    simp [hPointwiseAt]
  -- Convert the expectation of the squared norm into a trace of the second-moment matrix.
  rw [blueObjective_def]
  calc
    ∫ ω, ‖linearEstimator B Z ω - x‖ ^ 2 ∂μ
        = ∫ ω, ‖linearEstimator B N ω‖ ^ 2 ∂μ := by rw [hNormPointwise]
    _ = Matrix.trace (secondMomentMatrix μ (linearEstimator B N)) := by
          rw [ProbabilityTheory.expected_sqNorm_eq_trace_secondMomentMatrix hBN_memLp]
    _ = Matrix.trace (B * secondMomentMatrix μ N * Bᵀ) := by
          rw [MinimumVarianceLinear.secondMomentMatrix_linearEstimator hN_memLp B]
    _ = Matrix.trace (B * C_N * Bᵀ) := by
          rw [secondMomentMatrix_eq_covarianceMatrix_of_mean_zero hN_memLp hN_mean_zero, hN_cov]

/-- With injective design and centered, square-integrable noise of nonsingular covariance, the
Gauss–Markov estimator has a left-inverse coefficient, expectation `x`, and finite second moment. -/
theorem gaussMarkov_mem_blueAdmissibleSet
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {x : EuclideanSpace ℝ n} {K : Matrix m n ℝ} {C_N : Matrix m m ℝ}
    {N Z : Ω → EuclideanSpace ℝ m}
    (h_fullRank : Function.Injective K.toEuclideanLin)
    (hC_N : IsUnit C_N)
    (hN_memLp : MeasureTheory.MemLp N 2 μ)
    (hN_mean_zero : μ[N] = 0)
    (hN_cov : covarianceMatrix μ N = C_N)
    (h_model : Z = fun ω ↦ K.toEuclideanLin x + N ω) :
    linearEstimator (gaussMarkovOperator K C_N) Z ∈ blueAdmissibleSet K μ x Z := by
  have hC_N_posDef : C_N.PosDef := noiseCovariance_posDef hN_memLp hN_cov hC_N
  set B : Matrix n m ℝ := gaussMarkovOperator K C_N with hB
  have hBK : B * K = 1 := gaussMarkovOperator_mul_eq_one h_fullRank hC_N_posDef
  rw [mem_blueAdmissibleSet_iff]
  refine ⟨⟨B, rfl, hBK⟩, ?_, ?_⟩
  · -- Unbiasedness: split the deterministic signal from the zero-mean noise.
    have hNint : MeasureTheory.Integrable N μ := hN_memLp.integrable (by norm_num)
    have hBNint : MeasureTheory.Integrable (fun ω => B.toEuclideanLin (N ω)) μ :=
      (hN_memLp.continuousLinearMap_comp
        B.toEuclideanLin.toContinuousLinearMap).integrable (by norm_num)
    have hsplit : linearEstimator B Z =
        fun ω => B.toEuclideanLin (K.toEuclideanLin x) + B.toEuclideanLin (N ω) := by
      funext ω
      rw [linearEstimator_apply, h_model]
      simp
    rw [hsplit, MeasureTheory.integral_add (MeasureTheory.integrable_const _) hBNint,
      MeasureTheory.integral_const]
    have hBNzero : ∫ ω, B.toEuclideanLin (N ω) ∂μ = 0 := by
      have hcomm : ∫ ω, B.toEuclideanLin (N ω) ∂μ =
          B.toEuclideanLin (∫ ω, N ω ∂μ) :=
        ContinuousLinearMap.integral_comp_comm
          (B.toEuclideanLin : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ n).toContinuousLinearMap hNint
      rw [hcomm, hN_mean_zero, map_zero]
    rw [hBNzero, add_zero]
    have hμuniv : μ.real Set.univ = 1 := by simp
    rw [hμuniv, one_smul]
    rw [Matrix.toEuclideanLin_mul_apply, hBK, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply]
  · -- Finite second moment: a continuous linear image of an `L²` vector.
    have hZ_memLp : MeasureTheory.MemLp Z 2 μ := by
      rw [h_model]
      have hconst : MeasureTheory.MemLp (fun _ : Ω => K.toEuclideanLin x) 2 μ :=
        MeasureTheory.memLp_const _
      exact hconst.add hN_memLp
    have hcomp : MeasureTheory.MemLp (fun ω => B.toEuclideanLin (Z ω)) 2 μ :=
      hZ_memLp.continuousLinearMap_comp B.toEuclideanLin.toContinuousLinearMap
    have hEqfun : linearEstimator B Z = fun ω => B.toEuclideanLin (Z ω) := rfl
    rw [hEqfun]
    exact hcomp

/-- With injective design and centered, square-integrable noise of nonsingular covariance, the
Gauss–Markov estimator minimizes mean squared error over the admissible linear estimators. -/
theorem gaussMarkov_optimal
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {x : EuclideanSpace ℝ n} {K : Matrix m n ℝ} {C_N : Matrix m m ℝ}
    {N Z : Ω → EuclideanSpace ℝ m}
    (h_fullRank : Function.Injective K.toEuclideanLin)
    (hC_N : IsUnit C_N)
    (hN_memLp : MeasureTheory.MemLp N 2 μ)
    (hN_mean_zero : μ[N] = 0)
    (hN_cov : covarianceMatrix μ N = C_N)
    (h_model : Z = fun ω ↦ K.toEuclideanLin x + N ω) :
    IsMinOn (blueObjective μ x) (blueAdmissibleSet K μ x Z)
      (linearEstimator (gaussMarkovOperator K C_N) Z) := by
  have hC_N_posDef : C_N.PosDef := noiseCovariance_posDef hN_memLp hN_cov hC_N
  set B0 : Matrix n m ℝ := gaussMarkovOperator K C_N with hB0
  have hB0K : B0 * K = 1 := gaussMarkovOperator_mul_eq_one h_fullRank hC_N_posDef
  intro Xhat hX
  -- Every admissible estimator is `B Z` with `B * K = 1`.
  rw [mem_blueAdmissibleSet_iff] at hX
  obtain ⟨⟨B, hXeq, hBK⟩, _hmean, _hmem⟩ := hX
  subst hXeq
  change blueObjective μ x (linearEstimator B0 Z) ≤ blueObjective μ x (linearEstimator B Z)
  have hB : blueObjective μ x (linearEstimator B Z) =
      Matrix.trace (B * C_N * Bᵀ) :=
    blueObjective_eq_trace_of_leftInverse B hBK hN_memLp hN_mean_zero hN_cov h_model
  have hB0eq : blueObjective μ x (linearEstimator B0 Z) =
      Matrix.trace (B0 * C_N * B0ᵀ) :=
    blueObjective_eq_trace_of_leftInverse B0 hB0K hN_memLp hN_mean_zero hN_cov h_model
  rw [hB, hB0eq]
  -- Completion of squares: the remainder trace is nonnegative.
  have hcomp := trace_eq_gaussMarkov_add B h_fullRank hC_N_posDef hBK
  have hpsd : ((B - B0) * C_N * (B - B0)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hC_N_posDef.posSemidef.mul_mul_conjTranspose_same (B - B0)
  have hnn : 0 ≤ Matrix.trace ((B - B0) * C_N * (B - B0)ᵀ) :=
    Matrix.PosSemidef.trace_nonneg hpsd
  linarith

/-- In the additive linear observation model with injective design and centered, square-integrable
noise of nonsingular covariance, the precision-form Gauss–Markov estimator is best linear unbiased. -/
theorem isBestLinearUnbiasedEstimator_gaussMarkov
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {x : EuclideanSpace ℝ n} {K : Matrix m n ℝ} {C_N : Matrix m m ℝ}
    {N Z : Ω → EuclideanSpace ℝ m}
    (h_fullRank : Function.Injective K.toEuclideanLin)
    (hC_N : IsUnit C_N)
    (hN_memLp : MeasureTheory.MemLp N 2 μ)
    (hN_mean_zero : μ[N] = 0)
    (hN_cov : covarianceMatrix μ N = C_N)
    (h_model : Z = fun ω ↦ K.toEuclideanLin x + N ω) :
    IsBestLinearUnbiasedEstimator K μ x Z
      (linearEstimator (gaussMarkovOperator K C_N) Z) :=
  ⟨gaussMarkov_mem_blueAdmissibleSet
      h_fullRank hC_N hN_memLp hN_mean_zero hN_cov h_model,
    gaussMarkov_optimal
      h_fullRank hC_N hN_memLp hN_mean_zero hN_cov h_model⟩

end ProbabilityTheory.LinearModel
