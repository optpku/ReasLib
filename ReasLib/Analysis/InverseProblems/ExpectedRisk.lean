/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.InverseProblems.InfluenceMatrix
public import ReasLib.Analysis.InverseProblems.PredictiveRisk
public import ReasLib.Probability.Moments.WhiteNoise
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-!
# Expected predictive and residual risk

For a fixed influence matrix `A`, predictive error adds noise transformed by
`A` to the deterministic residual. The residual of noisy data instead uses
noise transformed by `A - 1`. Under semidiscrete white noise the expected
normalized squared norms both split into a deterministic squared residual
and a variance term. For the respective noise matrix `B`, the variance term
is the noise variance times the trace of `Bᵀ * B`, divided by the data
dimension. If `A` is symmetric these traces simplify to traces of squares.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

public section

noncomputable section

open scoped Matrix

namespace FilterRegularization

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v} [Fintype n] [DecidableEq n]

/-- The predictive error vector attached to a fixed influence matrix `A`, noiseless
data vector `gTrue`, and noise realization `noise`. -/
@[expose]
def predictiveError
    (A : Matrix n n ℝ) (gTrue noise : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  regularizedResidual A gTrue + A.toEuclideanLin noise

/-- The defining formula for `predictiveError`. -/
@[simp] theorem predictiveError_eq
    (A : Matrix n n ℝ) (gTrue noise : EuclideanSpace ℝ n) :
    predictiveError A gTrue noise = regularizedResidual A gTrue + A.toEuclideanLin noise := by
  -- This is the defining expansion of `predictiveError`.
  rfl

/-- The fixed-`A` expected predictive risk is the expectation of
`predictiveRisk (predictiveError A gTrue (η ω))`. -/
@[expose]
def expectedPredictiveRisk
    (μ : MeasureTheory.Measure Ω) (A : Matrix n n ℝ)
    (gTrue : EuclideanSpace ℝ n) (η : Ω → EuclideanSpace ℝ n) : ℝ :=
  ∫ ω, predictiveRisk (predictiveError A gTrue (η ω)) ∂μ

/-- The defining formula for `expectedPredictiveRisk`. -/
@[simp] theorem expectedPredictiveRisk_def
    (μ : MeasureTheory.Measure Ω) (A : Matrix n n ℝ)
    (gTrue : EuclideanSpace ℝ n) (η : Ω → EuclideanSpace ℝ n) :
    expectedPredictiveRisk μ A gTrue η =
      ∫ ω, predictiveRisk (predictiveError A gTrue (η ω)) ∂μ := by
  -- This is the defining integral for `expectedPredictiveRisk`.
  rfl

/-- The fixed-`A` expected residual risk is the expectation of
`predictiveRisk (regularizedResidual A (gTrue + η ω))`. -/
@[expose]
def expectedResidualRisk
    (μ : MeasureTheory.Measure Ω) (A : Matrix n n ℝ)
    (gTrue : EuclideanSpace ℝ n) (η : Ω → EuclideanSpace ℝ n) : ℝ :=
  ∫ ω, predictiveRisk (regularizedResidual A (gTrue + η ω)) ∂μ

/-- The defining formula for `expectedResidualRisk`. -/
@[simp] theorem expectedResidualRisk_def
    (μ : MeasureTheory.Measure Ω) (A : Matrix n n ℝ)
    (gTrue : EuclideanSpace ℝ n) (η : Ω → EuclideanSpace ℝ n) :
    expectedResidualRisk μ A gTrue η =
      ∫ ω, predictiveRisk (regularizedResidual A (gTrue + η ω)) ∂μ := by
  -- This is the defining integral for `expectedResidualRisk`.
  rfl

variable {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
variable {η : Ω → EuclideanSpace ℝ n} {σ : ℝ}

private theorem integral_predictiveRisk_add_matrix
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ)
    (b : EuclideanSpace ℝ n) (B : Matrix n n ℝ) :
    (∫ ω, predictiveRisk (b + B.toEuclideanLin (η ω)) ∂μ) =
      predictiveRisk b + (σ ^ 2 / (Fintype.card n : ℝ)) * Matrix.trace (Bᵀ * B) := by
  let noise : Ω → EuclideanSpace ℝ n := fun ω ↦ B.toEuclideanLin (η ω)
  let invCard : ℝ := (Fintype.card n : ℝ)⁻¹
  let cross : Ω → ℝ := fun ω ↦ (2 * invCard) * inner ℝ b (noise ω)
  let variance : Ω → ℝ := fun ω ↦ invCard * ‖noise ω‖ ^ 2
  let constBias : Ω → ℝ := fun _ ↦ predictiveRisk b
  have h₂ : (1 : ENNReal) ≤ 2 := by norm_num
  have hNoiseLp : MeasureTheory.MemLp noise 2 μ :=
    hη.memLp.continuousLinearMap_comp B.toEuclideanLin.toContinuousLinearMap
  have hNoiseInt : MeasureTheory.Integrable noise μ := hNoiseLp.integrable h₂
  have hNoiseSqInt : MeasureTheory.Integrable (fun ω ↦ ‖noise ω‖ ^ 2) μ :=
    hNoiseLp.integrable_norm_pow (p := 2) (by decide)
  have hCrossInt : MeasureTheory.Integrable cross μ :=
    (hNoiseInt.const_inner (𝕜 := ℝ) b).const_mul _
  have hVarianceInt : MeasureTheory.Integrable variance μ := hNoiseSqInt.const_mul _
  have hConstBiasInt : MeasureTheory.Integrable constBias μ := MeasureTheory.integrable_const _
  have hPointwise : (fun ω ↦ predictiveRisk (b + noise ω)) =
      fun ω ↦ constBias ω + (cross ω + variance ω) := by
    funext ω
    dsimp only [constBias, cross, variance, invCard]
    rw [predictiveRisk_def, predictiveRisk_def, norm_add_sq_real]
    simp only [div_eq_mul_inv]
    ring
  have hSplit :
      (∫ ω, constBias ω + (cross ω + variance ω) ∂μ) =
        (∫ ω, constBias ω ∂μ) + ((∫ ω, cross ω ∂μ) + ∫ ω, variance ω ∂μ) := by
    calc
      (∫ ω, constBias ω + (cross ω + variance ω) ∂μ) =
          (∫ ω, constBias ω ∂μ) + ∫ ω, cross ω + variance ω ∂μ :=
        MeasureTheory.integral_add hConstBiasInt (hCrossInt.add hVarianceInt)
      _ = _ := congrArg ((∫ ω, constBias ω ∂μ) + ·)
        (MeasureTheory.integral_add hCrossInt hVarianceInt)
  have hCrossZero : ∫ ω, cross ω ∂μ = 0 := by
    change ∫ ω, (2 * invCard) * inner ℝ b (B.toEuclideanLin (η ω)) ∂μ = 0
    rw [MeasureTheory.integral_const_mul, hη.integral_inner_matrix_eq_zero b B, mul_zero]
  have hVariance :
      (∫ ω, variance ω ∂μ) = (σ ^ 2 / (Fintype.card n : ℝ)) * Matrix.trace (Bᵀ * B) := by
    change (∫ ω, invCard * ‖B.toEuclideanLin (η ω)‖ ^ 2 ∂μ) = _
    rw [MeasureTheory.integral_const_mul, hη.integral_sqNorm_matrix_eq_trace B, div_eq_mul_inv]
    dsimp only [invCard]
    ring
  change (∫ ω, predictiveRisk (b + noise ω) ∂μ) = _
  rw [hPointwise, hSplit, hCrossZero, zero_add, hVariance]
  simp [constBias]

/-- Under a probability measure and semidiscrete white noise, the expected predictive
risk is the normalized squared deterministic residual plus the normalized trace
variance for the influence matrix `A`. -/
theorem expectedPredictiveRisk_eq_bias_add_trace_transpose_mul
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ)
    (A : Matrix n n ℝ) (gTrue : EuclideanSpace ℝ n) :
    expectedPredictiveRisk μ A gTrue η =
      predictiveRisk (regularizedResidual A gTrue) +
        (σ ^ 2 / (Fintype.card n : ℝ)) * Matrix.trace (Aᵀ * A) := by
  simpa only [expectedPredictiveRisk_def, predictiveError_eq] using
    integral_predictiveRisk_add_matrix hη (regularizedResidual A gTrue) A

/-- Under a probability measure and semidiscrete white noise, the expected residual
risk is the normalized squared deterministic residual plus the normalized trace
variance for the shifted influence matrix `A - 1`. -/
theorem expectedResidualRisk_eq_bias_add_trace_transpose_mul
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ)
    (A : Matrix n n ℝ) (gTrue : EuclideanSpace ℝ n) :
    expectedResidualRisk μ A gTrue η =
      predictiveRisk (regularizedResidual A gTrue) +
        (σ ^ 2 / (Fintype.card n : ℝ)) * Matrix.trace ((A - 1)ᵀ * (A - 1)) := by
  simpa only [expectedResidualRisk_def, regularizedResidual_add_eq] using
    integral_predictiveRisk_add_matrix hη (regularizedResidual A gTrue) (A - 1)

/-- For symmetric influence matrix `A`, the expected predictive risk under
semidiscrete white noise is the deterministic residual risk plus the normalized
variance given by the trace of `A ^ 2`. -/
theorem expectedPredictiveRisk_eq_bias_add_trace_sq_of_isSymm
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ)
    (A : Matrix n n ℝ) (gTrue : EuclideanSpace ℝ n) (hA : Matrix.IsSymm A) :
    expectedPredictiveRisk μ A gTrue η =
      predictiveRisk (regularizedResidual A gTrue) +
        (σ ^ 2 / (Fintype.card n : ℝ)) * Matrix.trace (A ^ 2) := by
  simpa only [hA.eq, pow_two] using
    expectedPredictiveRisk_eq_bias_add_trace_transpose_mul hη A gTrue

/-- For symmetric influence matrix `A`, the expected residual risk under
semidiscrete white noise is the deterministic residual risk plus the normalized
variance given by the trace of `(A - 1) ^ 2`. -/
theorem expectedResidualRisk_eq_bias_add_trace_sub_one_sq_of_isSymm
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ)
    (A : Matrix n n ℝ) (gTrue : EuclideanSpace ℝ n) (hA : Matrix.IsSymm A) :
    expectedResidualRisk μ A gTrue η =
      predictiveRisk (regularizedResidual A gTrue) +
        (σ ^ 2 / (Fintype.card n : ℝ)) * Matrix.trace ((A - 1) ^ 2) := by
  have hSubSymm : Matrix.IsSymm (A - 1) := hA.sub Matrix.isSymm_one
  simpa only [hSubSymm.eq, pow_two] using
    expectedResidualRisk_eq_bias_add_trace_transpose_mul hη A gTrue

end FilterRegularization

end
