/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.PredictiveRisk

/-!
# Backward steps of TSVD predictive risk

The pointwise and expected increments identify the signal and noise
contributions of the newly included singular mode.
-/

public section

noncomputable section

namespace TsvdEstimation

universe u v w

open MeasureTheory

/- A pointwise backward step replaces the squared signal contribution of the
new right singular mode, weighted by its squared singular value, with the
squared left-mode noise coefficient. Only one mode contributes, so the
identity needs no cross-mode noise correlation hypothesis. -/
#check (@_root_.TsvdEstimation.predictiveRiskStep_pointwise :
  ∀ {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (K : ℕ → H →L[ℝ] F) (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤) (fTrue : H) (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (_ : IsTsvdReconstructionFamily K S h_length Rtsvd) {n m : ℕ} (_ : 0 < m) (noise : F),
    ‖K n (FilterRegularization.estimationError (Rtsvd n m) (K n) fTrue noise)‖ ^ 2 -
      ‖K n (FilterRegularization.estimationError (Rtsvd n (m - 1)) (K n) fTrue noise)‖ ^ 2 =
    -((S n).singularValue ((S n).natIndex (h_length n) (m - 1)) ^ 2 *
        (inner ℝ ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H) fTrue) ^ 2) +
      (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) noise) ^ 2)

/- vogel | Chap07.Theorem_7_18 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_18.PredictiveRiskStep
The expected increment is the new mode's noise second moment minus its
algebraically decaying signal contribution, all divided by the data size.
-/
#check (@_root_.TsvdEstimation.predictiveRisk_backwardStep_eq_of_modeVariance :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F) (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤) (fTrue : H) (b c p q σ : ℝ)
    (η : ℕ → Ω → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (_ : IsTsvdReconstructionFamily K S h_length Rtsvd)
    {n m : ℕ} (_ : 0 < n) (_ : 0 < m) (_ : MemLp (η n) 2 μ)
    (_ : (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (_ : (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (_ : ∫ ω,
      (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) (η n ω)) ^ 2 ∂μ =
        σ ^ 2 / (n : ℝ)),
    expectedPredictiveRiskObjective μ K Rtsvd fTrue η n m -
      expectedPredictiveRiskObjective μ K Rtsvd fTrue η n (m - 1) =
    σ ^ 2 / (n : ℝ) ^ 2 - (b * c) / (n : ℝ) * (m : ℝ) ^ (-(p + q)))


section PredictiveRiskStep

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

variable (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
variable (K : ℕ → H →L[ℝ] F)
variable (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
variable (h_length : ∀ n, (S n).length = ⊤)
variable (fTrue : H) (b c p q σ : ℝ)
variable (η : ℕ → Ω → F)
variable (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
variable (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
variable (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
variable (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
variable
  (h_noise_modeVariance :
    ∀ n i,
      ∫ ω,
        (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
          σ ^ 2 / (n : ℝ))
variable (h_singularDecay :
  ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
variable (h_fourierDecay :
  ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
variable (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)

include h_b h_c h_p h_q h_σ h_noise_memLp h_noise_meanZero h_noise_modeVariance
  h_singularDecay h_fourierDecay h_tsvd

/-- For a TSVD family with the prescribed mode second moments and exact
algebraic square decay, the expected predictive-risk backward step is
`σ ^ 2 / n ^ 2 - (b * c / n) * m ^ (-(p + q))`. The numerator before
normalization is the noise second moment minus the signal contribution of the
newly included mode. -/
theorem expectedPredictiveRiskObjective_backwardStep_eq
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    expectedPredictiveRiskObjective μ K Rtsvd fTrue η n m -
        expectedPredictiveRiskObjective μ K Rtsvd fTrue η n (m - 1) =
      (σ ^ 2) / (n : ℝ) ^ 2 - (b * c) / (n : ℝ) * (m : ℝ) ^ (-(p + q)) :=
  predictiveRisk_backwardStep_eq_of_modeVariance μ K S h_length fTrue b c p q σ η Rtsvd h_tsvd
    hn hm (h_noise_memLp n) (h_singularDecay n) (h_fourierDecay n)
    (h_noise_modeVariance n (m - 1))

omit h_b h_c h_p h_q h_σ h_noise_memLp h_noise_meanZero h_noise_modeVariance
  h_singularDecay h_fourierDecay h_tsvd

end PredictiveRiskStep

end TsvdEstimation
