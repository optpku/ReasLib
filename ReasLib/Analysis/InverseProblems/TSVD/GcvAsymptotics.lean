/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.GcvLowerBound
public import ReasLib.Analysis.InverseProblems.TSVD.EstimationOptimality

/-!
# Asymptotic optimality of expected TSVD GCV cutoffs

The upper and lower cutoff bounds give equivalence to the real benchmark
profile and to a family minimizing expected squared estimation error.
-/

public section

open scoped Asymptotics TsvdEstimation.Notation
open TsvdEstimation

namespace TsvdGcv

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Once the eventual GCV minimizer is trapped below
the benchmark and above every fixed sub-benchmark multiple, the ratio squeeze
gives asymptotic equivalence with the explicit benchmark profile. -/
theorem IsOptimalFamilyEventually.isEquivalent_profile
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (mV : ℕ → ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_gcvOptimal : TsvdGcv.IsOptimalFamilyEventually μ K Rtsvd fTrue η mV)
    (h_optimalIndex_mem :
      ∀ᶠ n in Filter.atTop, optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ (mV n : ℝ))
      (optimalIndexProfile b c p q σ) := by
  have h_upper :
      ∀ᶠ n in Filter.atTop, (mV n : ℝ) ≤ (optimalIndex b c p q σ n : ℝ) :=
    (IsOptimalFamilyEventually.eventually_le_optimalIndex
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
      (Rtsvd := Rtsvd) (mV := mV) (h_b := h_b) (h_c := h_c) (h_p := h_p)
      (h_q := h_q) (h_σ := h_σ) (h_noise_memLp := h_noise_memLp)
      (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) (h_gcvOptimal := h_gcvOptimal)
      (h_optimalIndex_mem := h_optimalIndex_mem)).mono fun n hn ↦ by
        exact_mod_cast hn
  have h_beta_equiv :
      Asymptotics.IsEquivalent Filter.atTop
        (fun n ↦ (mV n : ℝ))
        (fun n ↦ (optimalIndex b c p q σ n : ℝ)) :=
    isEquivalent_optimalIndexCast_of_scaledBounds
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (mV := mV)
      (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
      h_upper
      (fun δ hδ_pos hδ_lt_one ↦
        IsOptimalFamilyEventually.eventually_scaledOptimalIndex_le
          (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
          (b := b) (c := c) (p := p) (q := q) (σ := σ) (δ := δ) (η := η)
          (Rtsvd := Rtsvd) (mV := mV) (h_b := h_b) (h_c := h_c) (h_p := h_p)
          (h_q := h_q) (h_σ := h_σ) (hδ_pos := hδ_pos) (hδ_lt_one := hδ_lt_one)
          (h_noise_memLp := h_noise_memLp)
          (h_noise_meanZero := h_noise_meanZero)
          (h_noise_modeVariance := h_noise_modeVariance)
          (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
          (h_tsvd := h_tsvd) (h_gcvOptimal := h_gcvOptimal)
          (h_optimalIndex_mem := h_optimalIndex_mem))
  -- Compose the ratio squeeze against `optimalIndex` with the existing
  -- benchmark/profile equivalence.
  exact
    h_beta_equiv.trans
      (optimalIndexCast_isEquivalent_profile b c p q σ h_b h_c h_p h_q h_σ)

/-- With the TSVD moment, decay and vanishing-nullspace hypotheses, estimation-risk
minimizers eventually lie strictly between zero and the sample size and equal
the benchmark floor or its predecessor. -/
private lemma estimationOptimalFamily_eventually_optimalIndexWindow_andInterior
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (mE : ℕ → ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_vanishingNullspaceComponent :
      FilterRegularization.HasVanishingNullspaceComponent K fTrue)
    (h_estOptimal :
      ParameterChoice.IsOptimalParameterFamily
        (expectedSqErrorObjective μ K Rtsvd fTrue η)
        𝒵
        mE) :
    ∀ᶠ n in Filter.atTop,
      (mE n = optimalIndex b c p q σ n ∨ mE n + 1 = optimalIndex b c p q σ n) ∧
        0 < mE n ∧ mE n < n := by
  have h_window :
      ∀ᶠ n in Filter.atTop,
        mE n = optimalIndex b c p q σ n ∨ mE n + 1 = optimalIndex b c p q σ n :=
    optimalFamily_eventually_optimalIndexWindow
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
      (Rtsvd := Rtsvd) (mE := mE) (h_b := h_b) (h_c := h_c) (h_p := h_p)
      (h_q := h_q) (h_σ := h_σ) (h_noise_memLp := h_noise_memLp)
      (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) (h_estOptimal := h_estOptimal)
      h_vanishingNullspaceComponent
  have h_interior :
      ∀ᶠ n in Filter.atTop, 0 < mE n ∧ mE n < n :=
    expectedSqErrorObjective_minimizer_interior_eventually
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
      (Rtsvd := Rtsvd) (mE := mE) (h_b := h_b) (h_c := h_c) (h_p := h_p)
      (h_q := h_q) (h_σ := h_σ) (h_noise_memLp := h_noise_memLp)
      (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) (hmin := fun n ↦ h_estOptimal n)
  -- Retain both possible minimizers when the threshold is an integer.
  filter_upwards [h_window, h_interior] with n hn_window hn_interior
  exact ⟨hn_window, hn_interior.1, hn_interior.2⟩

/-- Under the TSVD moment, decay and vanishing-nullspace hypotheses, an eventual GCV
minimizer and an estimation-risk minimizer have asymptotically equivalent
real casts because both are equivalent to the same real benchmark profile. -/
lemma IsOptimalFamilyEventually.isEquivalent_estimationOptimalFamily
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (mV mE : ℕ → ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_vanishingNullspaceComponent :
      FilterRegularization.HasVanishingNullspaceComponent K fTrue)
    (h_gcvOptimal : TsvdGcv.IsOptimalFamilyEventually μ K Rtsvd fTrue η mV)
    (h_estOptimal :
      ParameterChoice.IsOptimalParameterFamily
        (expectedSqErrorObjective μ K Rtsvd fTrue η)
        𝒵
        mE) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ (mV n : ℝ))
      (fun n ↦ (mE n : ℝ)) := by
  have h_est_bridge :
      ∀ᶠ n in Filter.atTop,
        (mE n = optimalIndex b c p q σ n ∨ mE n + 1 = optimalIndex b c p q σ n) ∧
          0 < mE n ∧ mE n < n :=
    estimationOptimalFamily_eventually_optimalIndexWindow_andInterior
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
      (Rtsvd := Rtsvd) (mE := mE) (h_b := h_b) (h_c := h_c) (h_p := h_p)
      (h_q := h_q) (h_σ := h_σ) (h_noise_memLp := h_noise_memLp)
      (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd)
      (h_vanishingNullspaceComponent := h_vanishingNullspaceComponent)
      (h_estOptimal := h_estOptimal)
  have h_optimalIndex_mem :
      ∀ᶠ n in Filter.atTop, optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n :=
    optimalIndex_eventually_mem_gcvAdmissible b c p q σ h_b h_c h_p h_q h_σ
  have h_mV_profile :
      Asymptotics.IsEquivalent Filter.atTop
        (fun n ↦ (mV n : ℝ))
        (optimalIndexProfile b c p q σ) :=
    IsOptimalFamilyEventually.isEquivalent_profile
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
      (Rtsvd := Rtsvd) (mV := mV) (h_b := h_b) (h_c := h_c) (h_p := h_p)
      (h_q := h_q) (h_σ := h_σ) (h_noise_memLp := h_noise_memLp)
      (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) (h_gcvOptimal := h_gcvOptimal)
      (h_optimalIndex_mem := h_optimalIndex_mem)
  have h_mE_profile :
      Asymptotics.IsEquivalent Filter.atTop
        (fun n ↦ (mE n : ℝ)) (optimalIndexProfile b c p q σ) :=
    optimalIndexWindow_isEquivalent_profile h_b h_c h_p h_q h_σ
      (h_est_bridge.mono fun _ hn ↦ hn.1)
  -- Both integer minimizers share the benchmark profile, so an exact
  -- equality with its floor is unnecessary.
  exact h_mV_profile.trans h_mE_profile.symm

/-- For the stated positive parameters, semistochastic noise, exact algebraic
decay, TSVD reconstruction and vanishing-nullspace hypotheses, an eventually
GCV-optimal cutoff is asymptotically optimal relative to a cutoff minimizing
expected squared estimation error. The estimation cutoff can equal the
benchmark floor or its predecessor. The all-mode positive second-moment law
at sample size one is incompatible with square-integrable noise. -/
theorem IsOptimalFamilyEventually.isAsymptoticallyOptimal
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H) (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (mV mE : ℕ → ℕ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_vanishingNullspaceComponent :
      FilterRegularization.HasVanishingNullspaceComponent K fTrue)
    (h_gcvOptimal : TsvdGcv.IsOptimalFamilyEventually μ K Rtsvd fTrue η mV)
    (h_estOptimal :
      ParameterChoice.IsOptimalParameterFamily
        (expectedSqErrorObjective μ K Rtsvd fTrue η)
        𝒵
        mE) :
    ParameterChoice.IsAsymptoticallyOptimal
      (fun n ↦ mV n)
      (fun n ↦ mE n) := by
  have h_equiv :
      Asymptotics.IsEquivalent Filter.atTop
        (fun n ↦ (mV n : ℝ))
        (fun n ↦ (mE n : ℝ)) :=
    IsOptimalFamilyEventually.isEquivalent_estimationOptimalFamily
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
      (Rtsvd := Rtsvd) (mV := mV) (mE := mE) (h_b := h_b) (h_c := h_c)
      (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
      (h_noise_memLp := h_noise_memLp)
      (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd)
      (h_vanishingNullspaceComponent := h_vanishingNullspaceComponent)
      (h_gcvOptimal := h_gcvOptimal) (h_estOptimal := h_estOptimal)
  exact ParameterChoice.IsAsymptoticallyOptimal.of_isEquivalent h_equiv

end

end TsvdGcv
