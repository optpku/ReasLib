/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.EstimationOptimality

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

/-- Companion to Theorem 7.16 (1). Under the concrete Chapter 7 positivity,
semistochastic white-noise, and algebraic decay hypotheses for the TSVD
expected squared estimation-error objective, the estimation-optimal
truncation-index family `mE` eventually avoids the boundary values `0` and `n`
of the admissible set `𝒵(n)`.

The boundary argument only uses the positivity and decay hypotheses: the
backward step at `1` is eventually `-b + σ² / (n c) < 0`, which excludes the
boundary index `0`, while the steps beyond `n` are positive (they grow like
`n ^ (p - 1)`), which excludes every index at or beyond the upper boundary
`n`. Assumption `(7.56)` is kept in the statement for fidelity to the source
formulation. -/
theorem optimalFamily_eventuallyAvoidsBoundary
    (_h_vanishingNullspaceComponent :
      FilterRegularization.HasVanishingNullspaceComponent K fTrue) :
    ∀ᶠ n in Filter.atTop, 0 < mE n ∧ mE n < n :=
  expectedSqErrorObjective_minimizer_interior_eventually
    (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
    (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η) (Rtsvd := Rtsvd)
    (mE := mE)
    (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
    (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
    (h_noise_modeVariance := h_noise_modeVariance)
    (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
    (h_tsvd := h_tsvd) (hmin := fun n ↦ h_estOptimal n)

/-- Theorem 7.16 (1). Under the concrete Chapter 7 positivity, semistochastic
white-noise, and algebraic decay hypotheses for the TSVD expected squared
estimation-error objective on `𝒵(n)`, any estimation-optimal truncation-index
family `mE` eventually takes one of the two admissible values adjacent to the
explicit benchmark floor formula `optimalIndex b c p q σ` from `(7.63)`.

The disjunctive form is forced by the tie case: Proposition 7.15 only locates
an interior minimizer within the one-step window
`optimalIndex - 1 ≤ mE n ≤ optimalIndex`, and both endpoints can be minimizers
simultaneously (this happens exactly when `(7.63)` is an integer). Assumption
`(7.56)` is kept in the statement for fidelity to the source formulation. -/
theorem optimalFamily_eq_optimalIndex_eventually
    (h_vanishingNullspaceComponent :
      FilterRegularization.HasVanishingNullspaceComponent K fTrue) :
    ∀ᶠ n in Filter.atTop,
      mE n = optimalIndex b c p q σ n ∨ mE n + 1 = optimalIndex b c p q σ n :=
  optimalFamily_eventually_optimalIndexWindow
    μ K S h_length fTrue b c p q σ η Rtsvd h_b h_c h_p h_q h_σ
    h_noise_memLp h_noise_meanZero h_noise_modeVariance h_singularDecay h_fourierDecay
    h_tsvd h_estOptimal h_vanishingNullspaceComponent

end

/- vogel | Chap07.Theorem_7_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_16
thm_7_16. Theorem 7.16 (Minimizer of Estimation Error for TSVD). Main
labeled source-facing entry.

The source theorem is recorded for the chosen estimation-optimal TSVD
truncation-index family `mE`, asserting the eventual floor formula together
with the matching asymptotic expected squared estimation-error profile. The
companion results expose the arbitrary-family boundary-avoidance claim and
the two source clauses separately. The floor clause is disjunctive because
`(7.63)` admits the tie `{optimalIndex - 1, optimalIndex}`. The asymptotic
clause is the second conjunct. -/
#check (_root_.TsvdEstimation.estimationOptimalFamily_spec :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H) (b c p q σ : ℝ) (η : ℕ → Ω → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (_h_b : 0 < b) (_h_c : 0 < c) (_h_p : 1 < p) (_h_q : 1 < q) (_h_σ : 0 < σ)
    (_h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (_h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (_h_noise_modeVariance : ∀ n i,
      ∫ ω, (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
        σ ^ 2 / (n : ℝ))
    (_h_singularDecay : ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (_h_fourierDecay : ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (_h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd) {mE : ℕ → ℕ}
    (_h_estOptimal : ParameterChoice.IsOptimalParameterFamily
      (expectedSqErrorObjective μ K Rtsvd fTrue η) 𝒵 mE)
    (_h_vanishingNullspaceComponent : FilterRegularization.HasVanishingNullspaceComponent K fTrue),
    (∀ᶠ n in Filter.atTop,
      mE n = optimalIndex b c p q σ n ∨ mE n + 1 = optimalIndex b c p q σ n) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (expectedSqErrorAlong μ K Rtsvd fTrue η mE)
        (optimalErrorBenchmark K fTrue b c p q σ))

/- Theorem 7.16 (2). The error equivalence holds for either cutoff in the window. -/
#check (_root_.TsvdEstimation.expectedSqErrorAlong_isEquivalent_of_optimalFamily :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H) (b c p q σ : ℝ) (η : ℕ → Ω → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (_h_b : 0 < b) (_h_c : 0 < c) (_h_p : 1 < p) (_h_q : 1 < q) (_h_σ : 0 < σ)
    (_h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (_h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (_h_noise_modeVariance : ∀ n i,
      ∫ ω, (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
        σ ^ 2 / (n : ℝ))
    (_h_singularDecay : ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (_h_fourierDecay : ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (_h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd) {mE : ℕ → ℕ}
    (_h_estOptimal : ParameterChoice.IsOptimalParameterFamily
      (expectedSqErrorObjective μ K Rtsvd fTrue η) 𝒵 mE)
    (_h_vanishingNullspaceComponent : FilterRegularization.HasVanishingNullspaceComponent K fTrue),
    Asymptotics.IsEquivalent Filter.atTop
      (expectedSqErrorAlong μ K Rtsvd fTrue η mE)
      (optimalErrorBenchmark K fTrue b c p q σ))

end TsvdEstimation
