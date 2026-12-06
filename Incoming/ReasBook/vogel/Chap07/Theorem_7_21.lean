/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.ParameterChoice
public import ReasLib.Analysis.InverseProblems.Tikhonov.Benchmark
public import ReasLib.Analysis.InverseProblems.Tikhonov.PowerRisk.Rates
import ReasLib.Analysis.InverseProblems.Tikhonov.EstimationRates
import ReasLib.Analysis.InverseProblems.Tikhonov.SpectralRisk

/-!
Theorem 7.21 (Minimizer of Estimation Error for Tikhonov Regularization).

Write `δₙ = σ²/n`, and let `βₙ` be the supplied positive critical root
sequence tending to zero. In the nonsaturated, critical, and saturated regimes,
respectively, the parameter equivalents (7.80) are
`C₁ δₙ^(p/(p+q))`, `βₙ`, and `C₂ δₙ^(p/(3p+1))`. The saturated parameter
coefficient uses the pointwise squared adjoint source norm.

The expected squared error equivalents (7.81) add the nullspace floor to
`C₃ δₙ^((q-1)/(p+q))`, `C₄ δₙ βₙ^(-(p+1)/p)`, and
`C₅ δₙ^(2p/(3p+1))`, respectively. The saturated error coefficient uses
the scalar squared source norm. The spectral error decomposition gives the
exact power-risk model with noise variance `δₙ`.
-/

public section

noncomputable section

namespace TikhonovEstimation

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable (μ : MeasureTheory.Measure Ω)
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

variable (K : ℕ → H →L[ℝ] F)
variable (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
variable (h_length : ∀ n, (S n).length = ⊤)
variable (fTrue : H) (b c p q σ : ℝ)
variable (η : ℕ → Ω → F)
variable (Rtikh : ℕ → ℝ → F →L[ℝ] H)
variable (alphaE betaE : ℕ → ℝ)

omit [CompleteSpace F] in
/-- The nonsaturated parameter formula in (7.80). -/
theorem optimalFamily_nonsaturated_isAsymptoticallyOptimal
    (h_model : PowerRisk.HasPowerRiskModel
      (expectedObjective μ K Rtikh fTrue η) (nullspaceErrorFloor K fTrue) b c p q σ)
    (h_alphaE : ParameterChoice.IsOptimalParameterFamily
      (expectedObjective μ K Rtikh fTrue η) admissibleParameters alphaE)
    (h_alphaE_pos : ∀ᶠ n in Filter.atTop, 0 < alphaE n)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_nonsaturated : -1 < 2 * p - q) :
    ParameterChoice.IsAsymptoticallyOptimal alphaE
      (nonsaturatedParameterBenchmark b c p q σ) :=
  PowerRisk.parameter_nonsaturated h_b h_c h_p h_q h_σ h_model h_alphaE h_alphaE_pos h_nonsaturated

end

/- vogel | Chap07.Theorem_7_21 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_21
Vogel, Theorem 7.21, formulas (7.80) and (7.81).
-/
#check (_root_.TikhonovEstimation.optimalEstimationAsymptotics :
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (K : ℕ → H →L[ℝ] F) (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤) (fTrue : H) (b c p q σ : ℝ)
    (η : ℕ → Ω → F) (Rtikh : ℕ → ℝ → F →L[ℝ] H) (alphaE betaE : ℕ → ℝ),
    PowerRisk.HasPowerRiskModel
      (expectedObjective μ K Rtikh fTrue η) (nullspaceErrorFloor K fTrue) b c p q σ →
    ParameterChoice.IsOptimalParameterFamily
      (expectedObjective μ K Rtikh fTrue η) admissibleParameters alphaE →
    (∀ᶠ n in Filter.atTop, 0 < alphaE n) →
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ →
    (∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p) →
    (∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q) →
    IsCriticalBenchmark b c p σ betaE →
    (∀ n, 0 < betaE n) →
    Filter.Tendsto betaE Filter.atTop (nhds 0) →
    OptimalParameterAsymptotics K S h_length fTrue b c p q σ alphaE betaE ∧
      OptimalExpectedErrorAsymptotics μ K fTrue b c p q σ η Rtikh alphaE betaE)

/- Exact power-risk model from the spectral expected-error decomposition. -/
#check (_root_.TikhonovEstimation.hasPowerRiskModel_of_spectralDecomposition :
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (K : ℕ → H →L[ℝ] F) (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤) (fTrue : H) (b c p q σ : ℝ)
    (η : ℕ → Ω → F) (Rtikh : ℕ → ℝ → F →L[ℝ] H),
    0 < b → 0 < c → 1 < p → 1 < q →
    (∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p) →
    (∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q) →
    (∀ᶠ n in Filter.atTop, ∀ α, 0 < α →
      expectedObjective μ K Rtikh fTrue η n α =
        (∑' i : ℕ+, (1 - SpectralFilter.tikhonov α
          ((S n).singularValueSequence (h_length n) i ^ 2)) ^ 2 *
          ((S n).generalizedFourierCoefficientSequence (h_length n)
            (fTrue - FilterRegularization.nullspaceComponent (K n) fTrue) i) ^ 2) +
        nullspaceErrorFloor K fTrue n +
        (σ ^ 2 / (n : ℝ)) * ∑' i : ℕ+,
          SpectralFilter.tikhonov α ((S n).singularValueSequence (h_length n) i ^ 2) ^ 2 /
            ((S n).singularValueSequence (h_length n) i ^ 2)) →
    PowerRisk.HasPowerRiskModel (expectedObjective μ K Rtikh fTrue η)
      (nullspaceErrorFloor K fTrue) b c p q σ)

end TikhonovEstimation
