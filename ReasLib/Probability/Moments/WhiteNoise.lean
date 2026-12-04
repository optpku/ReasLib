/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.Moments.SecondMomentMatrix
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Semidiscrete white noise

The model describes a square-integrable real Euclidean random vector with
zero mean and second-moment matrix `σ² I`. Its expected squared norm per
coordinate is `σ²` in positive dimension. Applying a fixed matrix `B`
preserves the zero mean and gives expected squared norm
`σ² * trace (Bᵀ * B)`.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

public section

noncomputable section

open scoped Matrix

namespace FilterRegularization

universe u v

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v} [Fintype n] [DecidableEq n]
variable {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
variable {η : Ω → EuclideanSpace ℝ n} {σ : ℝ}

/-- A real Euclidean random vector has semidiscrete white noise at scale `σ` if it has finite
second moment, zero Bochner mean, and uncentered second-moment matrix `σ ^ 2 • 1`. -/
@[mk_iff]
structure HasSemidiscreteWhiteNoiseModel
    (μ : MeasureTheory.Measure Ω) (η : Ω → EuclideanSpace ℝ n) (σ : ℝ) : Prop where
  /-- The noise has finite second moment. -/
  memLp : MeasureTheory.MemLp η 2 μ
  /-- The noise has mean zero. -/
  mean_zero : ∫ ω, η ω ∂μ = 0
  /-- The second-moment matrix is the isotropic matrix `σ ^ 2 • 1`. -/
  secondMoment_eq :
    ProbabilityTheory.secondMomentMatrix μ η = σ ^ 2 • (1 : Matrix n n ℝ)

namespace HasSemidiscreteWhiteNoiseModel

set_option linter.defProp false in
/-- Finite second moment, zero Bochner mean, and an uncentered second-moment matrix
of `σ ^ 2 • 1` give a semidiscrete white-noise model at scale `σ`. -/
def ofAssumptions
    (h_memLp : MeasureTheory.MemLp η 2 μ)
    (h_mean_zero : ∫ ω, η ω ∂μ = 0)
    (h_secondMoment :
      ProbabilityTheory.secondMomentMatrix μ η = σ ^ 2 • (1 : Matrix n n ℝ)) :
    HasSemidiscreteWhiteNoiseModel μ η σ :=
  { memLp := h_memLp
    mean_zero := h_mean_zero
    secondMoment_eq := h_secondMoment }

/-- Under a probability measure, the expected squared norm of semidiscrete white noise
equals the trace of its uncentered second-moment matrix. -/
theorem expected_sqNorm_eq_trace_secondMoment
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ) :
    ∫ ω, ‖η ω‖ ^ 2 ∂μ =
      Matrix.trace (ProbabilityTheory.secondMomentMatrix μ η) :=
  ProbabilityTheory.expected_sqNorm_eq_trace_secondMomentMatrix hη.memLp

/-- Under a probability measure, the expected squared norm of semidiscrete white noise
at scale `σ` equals the trace of the isotropic matrix `σ ^ 2 • 1`. -/
theorem expected_sqNorm_eq_trace_isotropic
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ) :
    ∫ ω, ‖η ω‖ ^ 2 ∂μ = Matrix.trace (σ ^ 2 • (1 : Matrix n n ℝ)) := by
  rw [expected_sqNorm_eq_trace_secondMoment hη, hη.secondMoment_eq]

/-- Under a probability measure, the expected squared Euclidean norm of semidiscrete
white noise at scale `σ`, divided by the cardinality of its nonempty finite coordinate
type, equals `σ ^ 2`. -/
theorem expected_sqNorm_div_card_eq [Nonempty n]
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ) :
    (∫ ω, ‖η ω‖ ^ 2 ∂μ) / (Fintype.card n : ℝ) = σ ^ 2 := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [expected_sqNorm_eq_trace_isotropic hη, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one]
  exact mul_div_cancel_right₀ _ hcard

/-- Under a probability measure, semidiscrete white noise has zero mean after
applying a fixed matrix `B` and pairing with a fixed vector `b`. -/
theorem integral_inner_matrix_eq_zero
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ)
    (b : EuclideanSpace ℝ n) (B : Matrix n n ℝ) :
    ∫ ω, inner ℝ b (B.toEuclideanLin (η ω)) ∂μ = 0 := by
  have h₂ : (1 : ENNReal) ≤ 2 := by norm_num
  have hηInt : MeasureTheory.Integrable η μ := hη.memLp.integrable h₂
  have hBInt : MeasureTheory.Integrable (fun ω ↦ B.toEuclideanLin (η ω)) μ :=
    (hη.memLp.continuousLinearMap_comp B.toEuclideanLin.toContinuousLinearMap).integrable h₂
  have hMean : ∫ ω, B.toEuclideanLin (η ω) ∂μ = 0 := by
    calc
      ∫ ω, B.toEuclideanLin (η ω) ∂μ =
          B.toEuclideanLin (∫ ω, η ω ∂μ) :=
        B.toEuclideanLin.toContinuousLinearMap.integral_comp_comm hηInt
      _ = 0 := by rw [hη.mean_zero, map_zero]
  rw [integral_inner (𝕜 := ℝ) hBInt b, hMean, inner_zero_right]

/-- Under a probability measure, the expected squared norm of semidiscrete white noise
at scale `σ` after applying a matrix `B` equals `σ ^ 2` times the trace of `Bᵀ * B`. -/
theorem integral_sqNorm_matrix_eq_trace
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ)
    (B : Matrix n n ℝ) :
    ∫ ω, ‖B.toEuclideanLin (η ω)‖ ^ 2 ∂μ =
      σ ^ 2 * Matrix.trace (Bᵀ * B) := by
  have hLinearEq :
      (fun ω ↦ B.toEuclideanLin (η ω)) = ProbabilityTheory.linearEstimator B η := by
    funext ω
    rw [ProbabilityTheory.linearEstimator_apply]
  have hNoiseLp : MeasureTheory.MemLp (fun ω ↦ B.toEuclideanLin (η ω)) 2 μ :=
    hη.memLp.continuousLinearMap_comp B.toEuclideanLin.toContinuousLinearMap
  rw [ProbabilityTheory.expected_sqNorm_eq_trace_secondMomentMatrix hNoiseLp,
    hLinearEq, ProbabilityTheory.MinimumVarianceLinear.secondMomentMatrix_linearEstimator
      hη.memLp B, hη.secondMoment_eq]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm B Bᵀ]

end HasSemidiscreteWhiteNoiseModel

end

end FilterRegularization
