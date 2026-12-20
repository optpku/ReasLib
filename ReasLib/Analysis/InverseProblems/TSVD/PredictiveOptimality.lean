/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.PredictiveRisk
public import ReasLib.Optimization.Optimality.OptimalFamily
import ReasLib.Analysis.InverseProblems.TSVD.EstimationBoundary
import ReasLib.Analysis.InverseProblems.TSVD.OptimalIndex

/-!
# Predictive-optimal TSVD cutoffs

Exact algebraic square decay and a white-noise moment law confine
predictive-optimal cutoffs to a two-index window. Predictive and squared
estimation risk minimizers eventually differ by at most one index.
-/

public section

open scoped TsvdEstimation.Notation

namespace TsvdEstimation

universe u v w

section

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
variable (mP mE : ℕ → ℕ)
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

/-- Under positive scales, exponents `p, q > 1`, exact algebraic square
decay, and the stated white-noise moment law, a TSVD family `mP` minimizing
the expected predictive risk on `𝒵(n)` eventually equals the benchmark floor
`optimalIndex b c p q σ n` or its predecessor.

At positive sample size `n` and cutoff `m`, the predictive-risk backward
difference `σ² / n² - (b * c / n) * m ^ (-(p + q))` is the squared
estimation-risk backward difference `-b * m ^ (-q) + (σ² / (n * c)) * m ^ p`
times the strictly positive factor `(c / n) * m ^ (-p)`. The shared sign
pattern gives the same one-step window for both objectives. Both endpoints
can minimize when the real balance point is an integer. -/
theorem predictiveOptimalFamily_eventually_optimalIndexWindow
    (h_predOptimal :
      ParameterChoice.IsOptimalParameterFamily
        (expectedPredictiveRiskObjective μ K Rtsvd fTrue η)
        𝒵
        mP) :
    ∀ᶠ n in Filter.atTop,
      mP n = optimalIndex b c p q σ n ∨ mP n + 1 = optimalIndex b c p q σ n := by
  filter_upwards [predictiveRisk_minimizer_interior_eventually
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η) (Rtsvd := Rtsvd)
      (mP := mP)
      (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
      (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) (hmin := fun n ↦ h_predOptimal n)] with n hn
  have hwindow := predictiveRisk_interiorMinimizer_window
    (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
    (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η) (Rtsvd := Rtsvd)
    (n := n) (mStar := mP n)
    (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
    (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
    (h_noise_modeVariance := h_noise_modeVariance)
    (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
    (h_tsvd := h_tsvd) (hn := lt_trans hn.1 hn.2) (hmin := h_predOptimal n)
    (hm_pos := hn.1) (hm_lt := hn.2)
  omega

/-- Under positive scales, exponents `p, q > 1`, exact algebraic square decay,
and the stated white-noise moment law, a predictive-optimal TSVD cutoff family
`mP` and a squared-estimation-error optimal family `mE` on `𝒵(n)` eventually
agree or differ by one index in either direction.

Both cutoff families lie in the same window between the benchmark floor
and its predecessor. At an integral balance point, a tie can put the two
minimizers at opposite endpoints of that window. -/
theorem predictiveOptimalFamily_eventually_within_one
    (h_predOptimal :
      ParameterChoice.IsOptimalParameterFamily
        (expectedPredictiveRiskObjective μ K Rtsvd fTrue η)
        𝒵
        mP)
    (h_estOptimal :
      ParameterChoice.IsOptimalParameterFamily
        (expectedSqErrorObjective μ K Rtsvd fTrue η)
        𝒵
        mE) :
    ∀ᶠ n in Filter.atTop,
      mP n = mE n ∨ mP n + 1 = mE n ∨ mE n + 1 = mP n := by
  filter_upwards [predictiveOptimalFamily_eventually_optimalIndexWindow
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η) (Rtsvd := Rtsvd)
      (mP := mP)
      (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
      (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) h_predOptimal,
    expectedSqErrorObjective_minimizer_interior_eventually
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η) (Rtsvd := Rtsvd)
      (mE := mE)
      (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
      (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) (hmin := fun n ↦ h_estOptimal n)] with n hPw hE
  -- Both families sit in the same one-step benchmark window.
  have hEw := interiorMinimizer_le_optimalIndex_bounds
    (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
    (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η) (Rtsvd := Rtsvd)
    (n := n) (mStar := mE n)
    (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
    (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
    (h_noise_modeVariance := fun k i _ ↦ h_noise_modeVariance k i)
    (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
    (h_tsvd := h_tsvd) (h_min := h_estOptimal n) (hm_pos := hE.1) (hm_lt := hE.2)
  omega

end

end TsvdEstimation
