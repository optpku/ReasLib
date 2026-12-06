/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.SpectralExpectedRisk

/-!
# Expected risks for spectral filter regularization

The influence matrix `Aα = K * Rα` has the spectral representation (7.39).
The predictive-error vector `pα` adds the noise propagated through `Aα` to the
signed noiseless residual. The residual vector `rα` applies `Aα - 1` to the
noisy forward data. Under semidiscrete white noise both expected normalized
squared errors have the same bias, with variance given by squared filter
weights for (7.46) and squared deviations from one for (7.47).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace FilterRegularization

universe u v

/- vogel | Chap07.Prop_7_8 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Prop_7_8
Spectral-sum form of the expected predictive risk in (7.46).
-/
#check (_root_.FilterRegularization.expectedPredictiveRisk_eq_spectralSum :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n] [DecidableEq n]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {K Rα U V : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    {fTrue : EuclideanSpace ℝ n} {η : Ω → EuclideanSpace ℝ n} {σ : ℝ},
    HasSemidiscreteWhiteNoiseModel μ η σ →
    K = U * Matrix.diagonal s * Vᵀ →
    HasReconstructionSpectralRep Rα U V wα s →
    (∫ ω, predictiveRisk
        (predictiveError (influenceMatrix K Rα) (K.toEuclideanLin fTrue) (η ω)) ∂μ) =
      (1 / (Fintype.card n : ℝ)) *
          ∑ i : n, (wα (s i ^ 2) - 1) ^ 2 * s i ^ 2 * (((Vᵀ).toEuclideanLin fTrue) i) ^ 2 +
        (σ ^ 2 / (Fintype.card n : ℝ)) * ∑ i : n, (wα (s i ^ 2)) ^ 2)

/- Spectral-sum form of the expected residual risk in (7.47). -/
#check (_root_.FilterRegularization.expectedResidualRisk_eq_spectralSum :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n] [DecidableEq n]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {K Rα U V : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    {fTrue : EuclideanSpace ℝ n} {η : Ω → EuclideanSpace ℝ n} {σ : ℝ},
    HasSemidiscreteWhiteNoiseModel μ η σ →
    K = U * Matrix.diagonal s * Vᵀ →
    HasReconstructionSpectralRep Rα U V wα s →
    (∫ ω, predictiveRisk
        (regularizedResidual (influenceMatrix K Rα) (K.toEuclideanLin fTrue + η ω)) ∂μ) =
      (1 / (Fintype.card n : ℝ)) *
          ∑ i : n, (wα (s i ^ 2) - 1) ^ 2 * s i ^ 2 * (((Vᵀ).toEuclideanLin fTrue) i) ^ 2 +
        (σ ^ 2 / (Fintype.card n : ℝ)) * ∑ i : n, (wα (s i ^ 2) - 1) ^ 2)

variable {Ω : Type u}
variable {n : Type v} [Fintype n] [DecidableEq n]

/-- Proposition 7.8 source object: the predictive-error vector `pα` under the
Chapter 7 semidiscrete model. -/
@[expose]
def pα
    (K Rα : Matrix n n ℝ) (fTrue : EuclideanSpace ℝ n)
    (η : Ω → EuclideanSpace ℝ n) : Ω → EuclideanSpace ℝ n :=
  fun ω ↦ predictiveError (influenceMatrix K Rα) (K.toEuclideanLin fTrue) (η ω)

/-- Proposition 7.8 source object: the residual vector `rα` under the Chapter 7
semidiscrete model. -/
@[expose]
def rα
    (K Rα : Matrix n n ℝ) (fTrue : EuclideanSpace ℝ n)
    (η : Ω → EuclideanSpace ℝ n) : Ω → EuclideanSpace ℝ n :=
  fun ω ↦ regularizedResidual (influenceMatrix K Rα) (K.toEuclideanLin fTrue + η ω)

/-- Evaluate the Chapter 7 residual vector `rα` at a sample `ω`. -/
@[simp] theorem rα_apply
    (K Rα : Matrix n n ℝ) (fTrue : EuclideanSpace ℝ n)
    (η : Ω → EuclideanSpace ℝ n) (ω : Ω) :
    rα K Rα fTrue η ω =
      regularizedResidual (influenceMatrix K Rα) (K.toEuclideanLin fTrue + η ω) := rfl

variable [MeasurableSpace Ω]
variable {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
variable {K Rα U V : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
variable {fTrue : EuclideanSpace ℝ n} {η : Ω → EuclideanSpace ℝ n} {σ : ℝ}

/-- Proposition 7.8 `(7.46)`, first displayed equality. Under the Chapter 7 SVD
and filter-factor representation of `Rα`, the expected normalized squared
predictive error `pα` equals the common bias term plus the variance trace term
`trace ((influenceMatrix K Rα) ^ 2)`. -/
theorem expectedPredictiveRisk_pα_eq_bias_add_trace_sq
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hRα : HasReconstructionSpectralRep Rα U V wα s) :
    (∫ ω, predictiveRisk
        (predictiveError (influenceMatrix K Rα) (K.toEuclideanLin fTrue) (η ω)) ∂μ) =
      predictiveRisk (regularizedResidual (influenceMatrix K Rα) (K.toEuclideanLin fTrue)) +
        (σ ^ 2 / (Fintype.card n : ℝ)) * Matrix.trace ((influenceMatrix K Rα) ^ 2) := by
  simpa only [expectedPredictiveRisk_def] using
    expectedPredictiveRisk_eq_bias_add_trace_sq_of_isSymm
      hη (influenceMatrix K Rα) (K.toEuclideanLin fTrue) (hRα.influenceMatrix hK).isSymm

/-- Proposition 7.8 `(7.47)`, first displayed equality. Under the Chapter 7 SVD
and filter-factor representation of `Rα`, the expected normalized squared
residual `rα` equals the common bias term plus the variance trace term
`trace ((influenceMatrix K Rα - 1) ^ 2)`. -/
theorem expectedResidualRisk_rα_eq_bias_add_trace_sub_one_sq
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hRα : HasReconstructionSpectralRep Rα U V wα s) :
    (∫ ω, predictiveRisk
        (regularizedResidual (influenceMatrix K Rα) (K.toEuclideanLin fTrue + η ω)) ∂μ) =
      predictiveRisk (regularizedResidual (influenceMatrix K Rα) (K.toEuclideanLin fTrue)) +
        (σ ^ 2 / (Fintype.card n : ℝ)) * Matrix.trace ((influenceMatrix K Rα - 1) ^ 2) := by
  simpa only [expectedResidualRisk_def] using
    expectedResidualRisk_eq_bias_add_trace_sub_one_sq_of_isSymm
      hη (influenceMatrix K Rα) (K.toEuclideanLin fTrue) (hRα.influenceMatrix hK).isSymm

/-- Proposition 7.8 `(7.46)`, second displayed equality. Under the Chapter 7
SVD/filter-factor setup, the expected normalized squared predictive error `pα`
rewrites to the spectral sum formula printed in the source. -/
theorem expectedPredictiveRisk_pα_eq_spectralSum
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hRα : HasReconstructionSpectralRep Rα U V wα s) :
    (∫ ω, predictiveRisk (pα K Rα fTrue η ω) ∂μ) =
      (1 / (Fintype.card n : ℝ)) *
          ∑ i : n, (wα (s i ^ 2) - 1) ^ 2 * s i ^ 2 * (((Vᵀ).toEuclideanLin fTrue) i) ^ 2 +
        (σ ^ 2 / (Fintype.card n : ℝ)) * ∑ i : n, (wα (s i ^ 2)) ^ 2 := by
  simpa only [pα, expectedPredictiveRisk_def] using
    (expectedPredictiveRisk_eq_spectralSum (fTrue := fTrue) hη hK hRα)

/-- Proposition 7.8 `(7.47)`, second displayed equality. Under the Chapter 7
SVD/filter-factor setup, the expected normalized squared residual `rα` rewrites
to the spectral sum formula printed in the source. -/
theorem expectedResidualRisk_rα_eq_spectralSum
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hRα : HasReconstructionSpectralRep Rα U V wα s) :
    (∫ ω, predictiveRisk (rα K Rα fTrue η ω) ∂μ) =
      (1 / (Fintype.card n : ℝ)) *
          ∑ i : n, (wα (s i ^ 2) - 1) ^ 2 * s i ^ 2 * (((Vᵀ).toEuclideanLin fTrue) i) ^ 2 +
        (σ ^ 2 / (Fintype.card n : ℝ)) * ∑ i : n, (wα (s i ^ 2) - 1) ^ 2 := by
  simpa only [rα, expectedResidualRisk_def] using
    (expectedResidualRisk_eq_spectralSum (fTrue := fTrue) hη hK hRα)

end FilterRegularization

end
