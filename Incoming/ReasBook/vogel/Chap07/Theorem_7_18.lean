/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.PredictiveOptimality

/-!
# Theorem 7.18. Minimizer of predictive risk for TSVD

These checks identify the eventual interior bounds, the benchmark window,
and the comparison with squared-estimation-error minimizers in Vogel's
analysis of truncated singular value decomposition.
-/

open TsvdEstimation
open scoped TsvdEstimation.Notation

universe u v w

/- Companion to Theorem 7.18. Under the concrete Chapter 7 positivity,
semistochastic white-noise, and algebraic decay hypotheses for the TSVD
expected predictive risk, a predictive-optimal truncation-index family `mP`
eventually avoids the boundary values `0` and `n` of `𝒵(n)`.

The argument is the one used for Theorem 7.16: the predictive-risk backward
step at index `1` is eventually `(σ² / n - b * c) / n < 0`, which excludes the
boundary index `0`, and past the diagonal the steps are eventually positive,
which excludes every index at or beyond `n`. -/
#check (_root_.TsvdEstimation.predictiveRisk_minimizer_interior_eventually :
  ∀ {Ω : Type u} [MeasurableSpace Ω]
    {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H) (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (_h_b : 0 < b) (_h_c : 0 < c) (_h_p : 1 < p) (_h_q : 1 < q) (_h_σ : 0 < σ)
    (_h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (_h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (_h_noise_modeVariance : ∀ n i,
      ∫ ω,
        (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
          σ ^ 2 / (n : ℝ))
    (_h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (_h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (_h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    {mP : ℕ → ℕ}
    (_hmin :
      ∀ n,
        IsMinOn (expectedPredictiveRiskObjective μ K Rtsvd fTrue η n) (admissibleIndexSet n) (mP n)),
    ∀ᶠ n in Filter.atTop, 0 < mP n ∧ mP n < n)

/- Theorem 7.18 (1). Any TSVD predictive-optimal truncation-index family on
the Chapter 7 admissible sets `𝒵(n)` eventually takes one of the two values
adjacent to the explicit benchmark `optimalIndex b c p q σ` from `(7.63)`.

As for Theorem 7.16, the disjunctive form is forced by the tie case: the
predictive risk and the expected squared estimation error have backward steps
`σ² / n² - (b c / n) m ^ (-(p + q))` and `-b m ^ (-q) + (σ² / (n c)) m ^ p`,
which differ by the strictly positive factor `(c / n) m ^ (-p)`, so they share
the same sign pattern and hence the same one-step minimizer window
`(7.61)`; both window endpoints can be minimizers when `(7.63)` is an integer. -/
#check (_root_.TsvdEstimation.predictiveOptimalFamily_eventually_optimalIndexWindow :
  ∀ {Ω : Type u} [MeasurableSpace Ω]
    {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H) (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (mP : ℕ → ℕ)
    (_h_b : 0 < b) (_h_c : 0 < c) (_h_p : 1 < p) (_h_q : 1 < q) (_h_σ : 0 < σ)
    (_h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (_h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (_h_noise_modeVariance : ∀ n i,
      ∫ ω,
        (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
          σ ^ 2 / (n : ℝ))
    (_h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (_h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (_h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (_h_predOptimal : ParameterChoice.IsOptimalParameterFamily
      (expectedPredictiveRiskObjective μ K Rtsvd fTrue η) 𝒵 mP),
    ∀ᶠ n in Filter.atTop,
      mP n = optimalIndex b c p q σ n ∨ mP n + 1 = optimalIndex b c p q σ n)

/- vogel | Chap07.Theorem_7_18 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_18
Theorem 7.18 (Minimizer of Predictive Risk for TSVD). For TSVD
regularization, a predictive-optimal truncation family `mP` and an
estimation-optimal family `mE` eventually differ by at most one truncation
index, so the two optimality criteria select the same minimizer up to the
`(7.63)` tie window.

The three-way disjunction records the tie case of `(7.63)`: the two objectives
have backward steps differing by the positive factor `(c / n) m ^ (-p)`, so the
minimizer window `(7.61)` has the two admissible endpoints
`optimalIndex - 1 ≤ m ≤ optimalIndex`, and `mP n` and `mE n` may occupy
different endpoints. -/
#check (_root_.TsvdEstimation.predictiveOptimalFamily_eventually_within_one :
  ∀ {Ω : Type u} [MeasurableSpace Ω]
    {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H) (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (mP mE : ℕ → ℕ)
    (_h_b : 0 < b) (_h_c : 0 < c) (_h_p : 1 < p) (_h_q : 1 < q) (_h_σ : 0 < σ)
    (_h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (_h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (_h_noise_modeVariance : ∀ n i,
      ∫ ω,
        (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
          σ ^ 2 / (n : ℝ))
    (_h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (_h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (_h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (_h_predOptimal : ParameterChoice.IsOptimalParameterFamily
      (expectedPredictiveRiskObjective μ K Rtsvd fTrue η) 𝒵 mP)
    (_h_estOptimal : ParameterChoice.IsOptimalParameterFamily
      (expectedSqErrorObjective μ K Rtsvd fTrue η) 𝒵 mE),
    ∀ᶠ n in Filter.atTop,
      mP n = mE n ∨ mP n + 1 = mE n ∨ mE n + 1 = mP n)
