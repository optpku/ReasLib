/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

import ReasLib.Analysis.InverseProblems.TSVD.ExpectedError

/-!
# Exercise 7.12: verify equation (7.48)

For TSVD, the source condition `fTrue = K.adjoint z` gives a squared bias bound
`α * ‖z‖ ^ 2`, and the noise amplification estimate gives `σ ^ 2 / α` when
`E ‖η‖ ^ 2 ≤ σ ^ 2`. Choosing `α = σ / ‖z‖` balances these terms and gives
`E ‖e_α‖ ^ 2 ≤ ‖f_{Null(K)}‖ ^ 2 + 2 * σ * ‖z‖`.

The noise bound is stated explicitly for the chosen data-space norm: `σ` here
bounds total root mean square noise, rather than each unnormalized coordinate.
-/

open MeasureTheory

universe u v w

#check (@_root_.TsvdEstimation.expectedSqEstimationError_le_of_adjoint_source :
  ∀ {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Ω : Type w} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) {α σ : ℝ} (_hα : 0 < α)
    {R : F →L[ℝ] H} (_hR : S.HasFilterRepresentation (SpectralFilter.tsvd α) R)
    (fTrue : H) (z : F) (_hsource : fTrue = K.adjoint z)
    {η : Ω → F} (_hη : MemLp η 2 μ) (_hmean : ∫ ω, η ω ∂μ = 0)
    (_henergy : ∫ ω, ‖η ω‖ ^ 2 ∂μ ≤ σ ^ 2),
    FilterRegularization.expectedSqEstimationError μ R K fTrue η ≤
      α * ‖z‖ ^ 2 + σ ^ 2 / α)

/- vogel | Chap07.Exercise_7_12 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Exercise_7_12
Equation (7.48) at the balanced TSVD cutoff. -/
#check (@_root_.TsvdEstimation.expectedSqEstimationError_le_at_balanced_cutoff :
  ∀ {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Ω : Type w} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) {σ : ℝ} (_hσ : 0 < σ)
    (fTrue : H) (z : F) (_hz : z ≠ 0) (_hsource : fTrue = K.adjoint z)
    {R : F →L[ℝ] H} (_hR : S.HasFilterRepresentation (SpectralFilter.tsvd (σ / ‖z‖)) R)
    {η : Ω → F} (_hη : MemLp η 2 μ) (_hmean : ∫ ω, η ω ∂μ = 0)
    (_henergy : ∫ ω, ‖η ω‖ ^ 2 ∂μ ≤ σ ^ 2),
    FilterRegularization.expectedSqEstimationError μ R K fTrue η ≤
      ‖FilterRegularization.nullspaceComponent K fTrue‖ ^ 2 + 2 * σ * ‖z‖)
