/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.FixedMatrixRisk

/-!
# Fixed-matrix predictive and residual risk

The predictive error adds the noise transformed by `A` to the noiseless
residual `(A - 1) gTrue`. The residual of noisy data adds the noise
transformed by `A - 1` to the same noiseless residual. Under the
semidiscrete white-noise model the mean-zero condition removes the mixed
term, leaving the normalized squared residual and a trace variance scaled
by `σ ^ 2` divided by the data dimension.
-/

open scoped Matrix

universe u v

open FilterRegularization

/- Predictive error is the noiseless regularized residual plus the noise
realization acted on by the influence matrix. -/
#check (_root_.FilterRegularization.predictiveError :
  ∀ {n : Type v} [Fintype n] [DecidableEq n],
    Matrix n n ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n → EuclideanSpace ℝ n)

#check (_root_.FilterRegularization.predictiveError_eq :
  ∀ {n : Type v} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (gTrue noise : EuclideanSpace ℝ n),
    predictiveError A gTrue noise = regularizedResidual A gTrue + A.toEuclideanLin noise)

/- Expected predictive risk integrates the normalized squared predictive error. -/
#check (_root_.FilterRegularization.expectedPredictiveRisk :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n] [DecidableEq n],
    MeasureTheory.Measure Ω → Matrix n n ℝ → EuclideanSpace ℝ n → (Ω → EuclideanSpace ℝ n) → ℝ)

#check (_root_.FilterRegularization.expectedPredictiveRisk_def :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n] [DecidableEq n]
    (μ : MeasureTheory.Measure Ω) (A : Matrix n n ℝ)
    (gTrue : EuclideanSpace ℝ n) (η : Ω → EuclideanSpace ℝ n),
    expectedPredictiveRisk μ A gTrue η =
      ∫ ω, predictiveRisk (predictiveError A gTrue (η ω)) ∂μ)

/- Expected residual risk integrates the normalized squared regularized residual
of the data after adding noise. -/
#check (_root_.FilterRegularization.expectedResidualRisk :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n] [DecidableEq n],
    MeasureTheory.Measure Ω → Matrix n n ℝ → EuclideanSpace ℝ n → (Ω → EuclideanSpace ℝ n) → ℝ)

#check (_root_.FilterRegularization.expectedResidualRisk_def :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n] [DecidableEq n]
    (μ : MeasureTheory.Measure Ω) (A : Matrix n n ℝ)
    (gTrue : EuclideanSpace ℝ n) (η : Ω → EuclideanSpace ℝ n),
    expectedResidualRisk μ A gTrue η =
      ∫ ω, predictiveRisk (regularizedResidual A (gTrue + η ω)) ∂μ)

/- The regularized residual distributes over addition of a noise vector. -/
#check (_root_.regularizedResidual_add_eq :
  ∀ {n : Type v} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (g noise : EuclideanSpace ℝ n),
    regularizedResidual A (g + noise) =
      regularizedResidual A g + (A - 1).toEuclideanLin noise)

/- The mean of semidiscrete white noise remains zero after applying a fixed
matrix and pairing with a fixed vector. -/
#check (_root_.FilterRegularization.HasSemidiscreteWhiteNoiseModel.integral_inner_matrix_eq_zero :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n] [DecidableEq n]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {η : Ω → EuclideanSpace ℝ n} {σ : ℝ},
    HasSemidiscreteWhiteNoiseModel μ η σ → ∀ (b : EuclideanSpace ℝ n) (B : Matrix n n ℝ),
      (∫ ω, inner ℝ b (B.toEuclideanLin (η ω)) ∂μ) = 0)

/- The expected squared norm of the matrix image of semidiscrete white noise
is the noise variance times the trace of the transpose–matrix product. -/
#check (_root_.FilterRegularization.HasSemidiscreteWhiteNoiseModel.integral_sqNorm_matrix_eq_trace :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n] [DecidableEq n]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {η : Ω → EuclideanSpace ℝ n} {σ : ℝ},
    HasSemidiscreteWhiteNoiseModel μ η σ → ∀ (B : Matrix n n ℝ),
      (∫ ω, ‖B.toEuclideanLin (η ω)‖ ^ 2 ∂μ) = σ ^ 2 * Matrix.trace (Bᵀ * B))

/- vogel | Chap07.Prop_7_8 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Prop_7_8.Risk
Under semidiscrete white noise, the expected predictive and residual risks
are the normalized squared noiseless residual plus the normalized trace
variance for `A` and `A - 1`, respectively. -/
#check (_root_.FilterRegularization.expectedPredictiveRisk_eq_bias_add_trace_transpose_mul :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n] [DecidableEq n]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {η : Ω → EuclideanSpace ℝ n} {σ : ℝ},
    HasSemidiscreteWhiteNoiseModel μ η σ → ∀ (A : Matrix n n ℝ) (gTrue : EuclideanSpace ℝ n),
      expectedPredictiveRisk μ A gTrue η =
        predictiveRisk (regularizedResidual A gTrue) +
          (σ ^ 2 / (Fintype.card n : ℝ)) * Matrix.trace (Aᵀ * A))

#check (_root_.FilterRegularization.expectedResidualRisk_eq_bias_add_trace_transpose_mul :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n] [DecidableEq n]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {η : Ω → EuclideanSpace ℝ n} {σ : ℝ},
    HasSemidiscreteWhiteNoiseModel μ η σ → ∀ (A : Matrix n n ℝ) (gTrue : EuclideanSpace ℝ n),
      expectedResidualRisk μ A gTrue η =
        predictiveRisk (regularizedResidual A gTrue) +
          (σ ^ 2 / (Fintype.card n : ℝ)) * Matrix.trace ((A - 1)ᵀ * (A - 1)))
