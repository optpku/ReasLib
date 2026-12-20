/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.NullspaceConvergence
public import ReasLib.Analysis.InverseProblems.TSVD.ErrorAsymptotics
public import ReasLib.Analysis.InverseProblems.TSVD.EstimationBoundary
public import ReasLib.Analysis.InverseProblems.TSVD.OptimalIndex
public import ReasLib.Optimization.Optimality.OptimalFamily

/-!
# Estimation-optimal TSVD cutoffs

Under exact algebraic decay and noise moment laws, an estimation-optimal cutoff
eventually belongs to a two-index window. The expected squared error along such
a family is asymptotic to a squared nullspace term plus a power-law term.
-/

public section

open scoped Asymptotics TsvdEstimation.Notation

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
variable {mE : ℕ → ℕ}
variable (h_estOptimal :
  ParameterChoice.IsOptimalParameterFamily
    (expectedSqErrorObjective μ K Rtsvd fTrue η)
    𝒵
    mE)

include h_b h_c h_p h_q h_σ h_noise_memLp h_noise_meanZero h_noise_modeVariance
  h_singularDecay h_fourierDecay h_tsvd h_estOptimal

/-- Suppose `b`, `c`, and `σ` are positive, `p, q > 1`, and the TSVD risk has
the stated semistochastic white-noise and exact algebraic square-decay laws.
Under the vanishing-nullspace hypothesis, a family `mE` minimizing the expected
squared estimation error on `𝒵(n)` eventually equals the benchmark floor
`optimalIndex b c p q σ n` or its predecessor.

At an interior minimizer the backward and forward risk differences place the
minimizer in the one-step window. Both candidates can minimize when the real
balance point is an integer. -/
theorem optimalFamily_eventually_optimalIndexWindow
    (_h_vanishingNullspaceComponent :
      FilterRegularization.HasVanishingNullspaceComponent K fTrue) :
    ∀ᶠ n in Filter.atTop,
      mE n = optimalIndex b c p q σ n ∨ mE n + 1 = optimalIndex b c p q σ n := by
  filter_upwards [expectedSqErrorObjective_minimizer_interior_eventually
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η) (Rtsvd := Rtsvd)
      (mE := mE)
      (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
      (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) (hmin := fun n ↦ h_estOptimal n)] with n hn
  -- The pointwise bounds confine an interior minimizer to the one-step window.
  have hwindow := interiorMinimizer_le_optimalIndex_bounds
    (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
    (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η) (Rtsvd := Rtsvd)
    (n := n) (mStar := mE n)
    (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
    (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
    (h_noise_modeVariance := fun k i _ ↦ h_noise_modeVariance k i)
    (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
    (h_tsvd := h_tsvd) (h_min := h_estOptimal n) (hm_pos := hn.1) (hm_lt := hn.2)
  omega

/-- Under the positive scale, semistochastic white-noise, exact algebraic
square-decay, and vanishing-nullspace hypotheses, the expected squared TSVD
estimation error along an optimal family `mE` is asymptotically equivalent to
`optimalErrorBenchmark K fTrue b c p q σ`, the squared nullspace component plus
the power-law profile.

The exact orthogonal decomposition separates the nullspace term, the signal
tail, and the retained-mode noise sum. Integral comparison gives
`∑_{j > m} j ^ (-q) ~ m ^ (1 - q) / (q - 1)` and
`∑_{j ≤ m} j ^ p ~ m ^ (p + 1) / (p + 1)`. Both cutoffs in the optimality
window give the same leading term, including when the balance point is integral. -/
theorem expectedSqErrorAlong_isEquivalent_of_optimalFamily
    (h_vanishingNullspaceComponent :
      FilterRegularization.HasVanishingNullspaceComponent K fTrue) :
    Asymptotics.IsEquivalent Filter.atTop
      (expectedSqErrorAlong μ K Rtsvd fTrue η mE)
      (optimalErrorBenchmark K fTrue b c p q σ) := by
  apply expectedSqErrorAlong_isEquivalent_of_optimalIndexWindow
    μ K S h_length fTrue h_b h_c h_p h_q h_σ η Rtsvd h_tsvd h_noise_memLp
    h_singularDecay h_fourierDecay
  · exact Filter.Eventually.of_forall (fun n i _ ↦ h_noise_modeVariance n i)
  · exact optimalFamily_eventually_optimalIndexWindow
      μ K S h_length fTrue b c p q σ η Rtsvd h_b h_c h_p h_q h_σ
      h_noise_memLp h_noise_meanZero h_noise_modeVariance h_singularDecay h_fourierDecay
      h_tsvd h_estOptimal h_vanishingNullspaceComponent

/-- Under the stated positivity, exact power-law decay, semistochastic
white-noise, and vanishing-nullspace hypotheses, an estimation-optimal TSVD
family `mE` eventually equals the benchmark floor or its predecessor, and its
expected squared error is asymptotically equivalent to the squared nullspace
component plus the power-law benchmark. -/
theorem estimationOptimalFamily_spec
    (h_vanishingNullspaceComponent :
      FilterRegularization.HasVanishingNullspaceComponent K fTrue) :
    (∀ᶠ n in Filter.atTop,
        mE n = optimalIndex b c p q σ n ∨ mE n + 1 = optimalIndex b c p q σ n) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (expectedSqErrorAlong μ K Rtsvd fTrue η mE)
        (optimalErrorBenchmark K fTrue b c p q σ) := by
  refine ⟨optimalFamily_eventually_optimalIndexWindow
    (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
    (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η) (Rtsvd := Rtsvd)
    (mE := mE)
    (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
    (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
    (h_noise_modeVariance := h_noise_modeVariance)
    (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
    (h_tsvd := h_tsvd) (h_estOptimal := h_estOptimal)
    h_vanishingNullspaceComponent, ?_⟩
  exact expectedSqErrorAlong_isEquivalent_of_optimalFamily
    (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
    (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η) (Rtsvd := Rtsvd)
    (mE := mE)
    (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
    (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
    (h_noise_modeVariance := h_noise_modeVariance)
    (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
    (h_tsvd := h_tsvd) (h_estOptimal := h_estOptimal)
    h_vanishingNullspaceComponent

end

end TsvdEstimation
