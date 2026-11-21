/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.Moments.SecondMomentMatrix
import Mathlib.Tactic.MkIffOfInductiveProp

public section

noncomputable section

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

end HasSemidiscreteWhiteNoiseModel

end

end FilterRegularization
