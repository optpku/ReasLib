/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.EstimationComparison

/-!
# Remark 7.22

The optimal expected squared estimation-error parameter rates in (7.65) and
(7.80) both have exponent `p / (p + q)` in the normalized noise variance
`σ ^ 2 / n` when `2 * p - q > -1`. When `2 * p - q < -1`, the Tikhonov
exponent saturates at `p / (3 * p + 1)`, independent of `q`. TSVD retains
its exponent, and the Tikhonov parameter is little-o of the TSVD parameter.
The spectral decay laws, including the Fourier-coefficient decay in (7.53),
also give the source condition `fTrue ∈ (K_n^* K_n).range` for true vectors
orthogonal to the kernels.
-/

open Filter TikhonovEstimation
open scoped Asymptotics

universe u v w

/- vogel | Chap07.Remark_7_22 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Remark_7_22 -/
#check (_root_.TikhonovEstimation.compareOptimalParameterRates :
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (K : ℕ → H →L[ℝ] F) (fTrue : H) (b c p q σ : ℝ)
    (η : ℕ → Ω → F) (Rtikh : ℕ → ℝ → F →L[ℝ] H) (alphaE : ℕ → ℝ),
    PowerRisk.HasPowerRiskModel
      (expectedObjective μ K Rtikh fTrue η) (nullspaceErrorFloor K fTrue) b c p q σ →
    ParameterChoice.IsOptimalParameterFamily
      (expectedObjective μ K Rtikh fTrue η) admissibleParameters alphaE →
    (∀ᶠ n in atTop, 0 < alphaE n) →
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ →
    ParameterChoice.IsOrderOptimalWith (TsvdEstimation.parameterConstant b c p q)
      (TsvdEstimation.optimalFilterParameter b c p q σ)
      (fun n ↦ ((σ ^ 2) / (n : ℝ)) ^ (p / (p + q))) ∧
    (-1 < 2 * p - q →
      ParameterChoice.IsOrderOptimalWith (parameterConstantC1 b c p q) alphaE
        (fun n ↦ ((σ ^ 2) / (n : ℝ)) ^ (p / (p + q)))) ∧
    (2 * p - q < -1 →
      ParameterChoice.IsOrderOptimalWith
        (parameterConstantC2 c p (scalarSourceNormSq b c p q)) alphaE
        (fun n ↦ ((σ ^ 2) / (n : ℝ)) ^ (p / (3 * p + 1))) ∧
      alphaE =o[atTop] TsvdEstimation.optimalFilterParameter b c p q σ ∧
      ∀ (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
        (h_length : ∀ n, (S n).length = ⊤),
        (∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p) →
        (∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q) →
        (∀ n, fTrue ∈ (K n).kerᗮ) →
        ∀ n, fTrue ∈ ((K n).adjoint.comp (K n)).range))
