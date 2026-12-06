/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.PredictiveRisk

/-!
# Exercise 7.14: exclude the two TSVD predictive-risk endpoints

For the normalized noise model, each of the first `n` left singular modes has
second moment `σ² / n`. The predictive-risk backward step at mode `m` is
`(σ² / n - b * c * m ^ (-(p + q))) / n`. At `m = 1` this is eventually
negative, whereas at `m = n` it is eventually positive. The admissible
neighbours `1` and `n - 1` therefore exclude the endpoints `0` and `n`.

The moment hypothesis is restricted to the observed modes `i < n`; it places
no white-noise condition on the remaining infinite singular system. The
single-mode step below only needs square-integrability and that mode's
second moment.
-/

open scoped TsvdEstimation.Notation Topology
open Filter MeasureTheory TsvdEstimation

universe u v w

/- vogel | Chap07.Exercise_7_14 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Exercise_7_14
Under the prescribed second moments in the observed modes, neither endpoint
of the admissible truncation interval minimizes predictive risk for large data sizes.
-/
#check (@_root_.TsvdEstimation.predictiveRisk_endpoints_not_minimizers_eventually :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F) (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H) (b c p q σ : ℝ)
    (η : ℕ → Ω → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (_ : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (_ : ∀ n, MemLp (η n) 2 μ)
    (_ : ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (_ : ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (_ : 0 < b) (_ : 0 < c) (_ : 1 < p) (_ : 1 < q) (_ : 0 < σ)
    (_ : ∀ n i, i < n → ∫ ω,
      (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
        σ ^ 2 / (n : ℝ)),
    ∀ᶠ n in atTop,
      ¬ IsMinOn (expectedPredictiveRiskObjective μ K Rtsvd fTrue η n) (𝒵(n)) 0 ∧
        ¬ IsMinOn (expectedPredictiveRiskObjective μ K Rtsvd fTrue η n) (𝒵(n)) n)

#check (@_root_.TsvdEstimation.expectedPredictiveRiskObjective_backwardStep_eq_of_modeSecondMoment :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F) (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H) (b c p q : ℝ)
    (η : ℕ → Ω → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (_ : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (_ : ∀ n, MemLp (η n) 2 μ)
    (_ : ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (_ : ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q),
    ∀ {n m : ℕ} (_ : 0 < m) {τ : ℝ},
    (∫ ω, (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) (η n ω)) ^ 2 ∂μ = τ) →
      expectedPredictiveRiskObjective μ K Rtsvd fTrue η n m -
        expectedPredictiveRiskObjective μ K Rtsvd fTrue η n (m - 1) =
      (τ - b * c * (m : ℝ) ^ (-(p + q))) / (n : ℝ))

#check (@_root_.TsvdEstimation.predictiveRisk_lowerEndpoint_not_minimizer_eventually :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F) (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H) (b c p q σ : ℝ)
    (η : ℕ → Ω → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (_ : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (_ : ∀ n, MemLp (η n) 2 μ)
    (_ : ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (_ : ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (_ : 0 < b) (_ : 0 < c)
    (_ : ∀ n i, i < n → ∫ ω,
      (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
        σ ^ 2 / (n : ℝ)),
    ∀ᶠ n in atTop,
      ¬ IsMinOn (expectedPredictiveRiskObjective μ K Rtsvd fTrue η n) (𝒵(n)) 0)

#check (@_root_.TsvdEstimation.predictiveRisk_upperEndpoint_not_minimizer_eventually :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F) (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H) (b c p q σ : ℝ)
    (η : ℕ → Ω → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (_ : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (_ : ∀ n, MemLp (η n) 2 μ)
    (_ : ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (_ : ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (_ : 1 < p) (_ : 1 < q) (_ : 0 < σ)
    (_ : ∀ n i, i < n → ∫ ω,
      (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
        σ ^ 2 / (n : ℝ)),
    ∀ᶠ n in atTop,
      ¬ IsMinOn (expectedPredictiveRiskObjective μ K Rtsvd fTrue η n) (𝒵(n)) n)
