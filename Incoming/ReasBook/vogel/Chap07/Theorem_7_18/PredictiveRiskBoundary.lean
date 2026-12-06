/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.Benchmark
public import ReasLib.Analysis.InverseProblems.TSVD.PredictiveRisk

/-!
# Predictive-risk boundary comparisons for TSVD

The two benchmark spellings in (7.63) and (7.61) agree. The scalar increment
and boundary comparisons give the predictive-risk analogue of the benchmark
window (7.61) and eventual interiority of the minimizing cutoff.
-/

namespace TsvdEstimation

universe u v w

open Filter MeasureTheory

/- For positive amplitudes `b` and `c` and positive sample size `n`, the
negative real power of the normalized noise-to-signal ratio equals the
real profile whose floor is the optimal TSVD truncation benchmark.
-/
#check (@_root_.TsvdEstimation.balancePoint_eq_optimalIndexProfile :
  ∀ (b c p q σ : ℝ) {n : ℕ} (hn : 0 < n)
    (hb : 0 < b) (hc : 0 < c),
    (((1 / (b * c)) * (σ ^ 2 / (n : ℝ))) ^ (-(1 / (p + q)))) =
      optimalIndexProfile b c p q σ n)

/- At positive sample size and cutoff and for nonzero `c`, the scalar predictive-risk
increment is the estimation-error increment scaled by `(c / n) * m ^ (-p)`.
For positive `c` the multiplier is positive, so the increments have the same sign.
-/
#check (@_root_.TsvdEstimation.predictiveStep_eq_mul_estimationStep :
  ∀ {b c p q σ : ℝ}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hc : c ≠ 0),
    σ ^ 2 / (n : ℝ) ^ 2 - (b * c) / (n : ℝ) * (m : ℝ) ^ (-(p + q)) =
      ((c / (n : ℝ)) * (m : ℝ) ^ (-p)) *
        (-b * (m : ℝ) ^ (-q) + (σ ^ 2 / (n : ℝ)) * (1 / c) * (m : ℝ) ^ p))

/- The scalar predictive-risk increment is nondecreasing on positive cutoffs
when the signal amplitude product and the exponent sum are nonnegative.
-/
#check (@_root_.TsvdEstimation.predictiveStep_mono :
  ∀ {b c p q σ : ℝ} {n j₁ j₂ : ℕ}
    (h1 : 0 < j₁) (h12 : j₁ ≤ j₂) (hbc : 0 ≤ b * c) (hpq : 0 ≤ p + q),
    σ ^ 2 / (n : ℝ) ^ 2 - (b * c) / (n : ℝ) * (j₁ : ℝ) ^ (-(p + q)) ≤
      σ ^ 2 / (n : ℝ) ^ 2 - (b * c) / (n : ℝ) * (j₂ : ℝ) ^ (-(p + q)))

/- At the sample-size cutoff, the scalar predictive-risk increment is eventually
positive for positive `b, c, σ` and `p, q > 1`. The decaying signal term is bounded
by `b * c / n ^ 3`, which is smaller than `σ ^ 2 / n ^ 2` once `n > b * c / σ ^ 2`.
-/
#check (@_root_.TsvdEstimation.predictiveStep_diagonal_pos_eventually :
  ∀ {b c p q σ : ℝ}
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ),
    ∀ᶠ n : ℕ in atTop,
      0 < σ ^ 2 / (n : ℝ) ^ 2 - (b * c) / (n : ℝ) * (n : ℝ) ^ (-(p + q)))

/- Under exact algebraic square decay with positive amplitudes and square-integrable
noise with observed-mode second moment `σ ^ 2 / n`, cutoff `1` eventually has smaller
expected predictive risk than cutoff `0`.
-/
#check (@_root_.TsvdEstimation.predictiveRisk_one_lt_zero_eventually :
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
    (h_b : 0 < b) (h_c : 0 < c)
    (h_noise_memLp : ∀ n, MemLp (η n) 2 μ)
    (h_noise_modeVariance : ∀ n i, i < n → ∫ ω,
      (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
        σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd),
    ∀ᶠ n : ℕ in atTop,
      expectedPredictiveRiskObjective μ K Rtsvd fTrue η n 1 <
        expectedPredictiveRiskObjective μ K Rtsvd fTrue η n 0)

/- Under exact algebraic square decay with positive amplitudes and `p, q > 1`,
and square-integrable noise with observed-mode second moment `σ ^ 2 / n` for
positive `σ`, cutoff `n - 1` eventually has smaller predictive risk than cutoff `n`.
-/
#check (@_root_.TsvdEstimation.predictiveRisk_pred_lt_self_eventually :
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
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MemLp (η n) 2 μ)
    (h_noise_modeVariance : ∀ n i, i < n → ∫ ω,
      (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
        σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd),
    ∀ᶠ n : ℕ in atTop,
      expectedPredictiveRiskObjective μ K Rtsvd fTrue η n (n - 1) <
        expectedPredictiveRiskObjective μ K Rtsvd fTrue η n n)

/- If the scalar predictive-risk increment is positive at the positive sample
size `n`, then the predictive risk at `n` is no greater than at any cutoff
`m ≥ n`. This uses exact algebraic square decay with nonnegative `b * c` and
`p + q`, and the noise second-moment law in every mode at sample size `n`.
-/
#check (@_root_.TsvdEstimation.predictiveRisk_le_of_diagonalStep_pos :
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
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    {n : ℕ} (hn : 0 < n) (hbc : 0 ≤ b * c) (hpq : 0 ≤ p + q)
    (h_noise_memLp : MemLp (η n) 2 μ)
    (h_singularDecay : (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay : (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_noise_modeVariance : ∀ i, ∫ ω,
      (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
        σ ^ 2 / (n : ℝ))
    (hstep : 0 < σ ^ 2 / (n : ℝ) ^ 2 - (b * c) / (n : ℝ) * (n : ℝ) ^ (-(p + q)))
    {m : ℕ} (hmn : n ≤ m),
    expectedPredictiveRiskObjective μ K Rtsvd fTrue η n n ≤
      expectedPredictiveRiskObjective μ K Rtsvd fTrue η n m)

/- vogel | Chap07.Theorem_7_18 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_18.PredictiveRiskBoundary
The predictive-risk analogue of the one-step benchmark window (7.61).
-/
#check (@_root_.TsvdEstimation.predictiveRisk_interiorMinimizer_window :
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
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance : ∀ n i,
      ∫ ω,
        (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
          σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    {n mStar : ℕ} (hn : 0 < n)
    (hmin :
      IsMinOn (expectedPredictiveRiskObjective μ K Rtsvd fTrue η n)
        (admissibleIndexSet n) mStar)
    (hm_pos : 0 < mStar) (hm_lt : mStar < n),
    optimalIndex b c p q σ n - 1 ≤ mStar ∧ mStar ≤ optimalIndex b c p q σ n)

/- With positive amplitudes and noise scale, exact algebraic square decay with
`p, q > 1`, and square-integrable noise with normalized second moments in all
modes, any family of predictive-risk minimizers on the admissible intervals
eventually lies strictly between `0` and `n`.
-/
#check (@_root_.TsvdEstimation.predictiveRisk_minimizer_interior_eventually :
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
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance : ∀ n i,
      ∫ ω,
        (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
          σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    {mP : ℕ → ℕ}
    (hmin :
      ∀ n,
        IsMinOn (expectedPredictiveRiskObjective μ K Rtsvd fTrue η n) (admissibleIndexSet n) (mP n)),
    ∀ᶠ n in atTop, 0 < mP n ∧ mP n < n)

end TsvdEstimation
