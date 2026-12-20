/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.ExpectedEstimationError
public import ReasLib.Analysis.InverseProblems.Nullspace
public import ReasLib.Analysis.InverseProblems.TSVD.SpectralBounds

/-!
# Expected squared error for truncated singular value decomposition

For an adjoint source and centered square-integrable noise, the TSVD error is
bounded by a sum of a squared bias bound and an integrated noise bound.
Balancing the two terms gives the bound at the a priori cutoff.
-/

public section

noncomputable section

open MeasureTheory

namespace TsvdEstimation

universe u v

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- At positive cutoff `α` and under the adjoint source condition `fTrue = K.adjoint z`,
TSVD has expected squared error at most `α * ‖z‖ ^ 2 + σ ^ 2 / α` for centered
square-integrable noise whose total expected squared norm is at most `σ ^ 2`. -/
theorem expectedSqEstimationError_le_of_adjoint_source {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) {α σ : ℝ} (hα : 0 < α)
    {R : F →L[ℝ] H} (hR : S.HasFilterRepresentation (SpectralFilter.tsvd α) R)
    (fTrue : H) (z : F) (hsource : fTrue = K.adjoint z)
    {η : Ω → F} (hη : MemLp η 2 μ) (hmean : ∫ ω, η ω ∂μ = 0)
    (henergy : ∫ ω, ‖η ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    FilterRegularization.expectedSqEstimationError μ R K fTrue η ≤
      α * ‖z‖ ^ 2 + σ ^ 2 / α := by
  have hLp : MemLp (fun ω ↦ R (η ω)) 2 μ := hη.continuousLinearMap_comp R
  have hvar : ∫ ω, ‖R (η ω)‖ ^ 2 ∂μ ≤ σ ^ 2 / α := by
    calc
      _ ≤ ∫ ω, ‖η ω‖ ^ 2 / α ∂μ :=
        integral_mono (hLp.integrable_norm_pow (by decide))
          ((hη.integrable_norm_pow (by decide)).div_const α)
          (fun ω ↦ tsvd_reconstruction_norm_sq_le S hα hR (η ω))
      _ = (∫ ω, ‖η ω‖ ^ 2 ∂μ) / α := integral_div α _
      _ ≤ _ := div_le_div_of_nonneg_right henergy hα.le
  rw [FilterRegularization.expectedSqEstimationError_eq_bias_add_noise_of_mean_zero μ K R fTrue hη hmean]
  exact add_le_add (by simpa only [hsource] using tsvd_adjoint_bias_norm_sq_le S hα hR z) hvar

/-- With `fTrue = K.adjoint z` and the TSVD
choice `α = σ / ‖z‖`, the expected squared estimation error is bounded by the
nullspace floor plus `2 * σ * ‖z‖`. The side conditions `σ > 0` and `z ≠ 0`
ensure a positive cutoff. The noise is square-integrable, has mean zero, and
has total expected squared norm at most `σ ^ 2`. -/
theorem expectedSqEstimationError_le_at_balanced_cutoff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) {σ : ℝ} (hσ : 0 < σ)
    (fTrue : H) (z : F) (hz : z ≠ 0) (hsource : fTrue = K.adjoint z)
    {R : F →L[ℝ] H} (hR : S.HasFilterRepresentation (SpectralFilter.tsvd (σ / ‖z‖)) R)
    {η : Ω → F} (hη : MemLp η 2 μ) (hmean : ∫ ω, η ω ∂μ = 0)
    (henergy : ∫ ω, ‖η ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    FilterRegularization.expectedSqEstimationError μ R K fTrue η ≤
      ‖FilterRegularization.nullspaceComponent K fTrue‖ ^ 2 + 2 * σ * ‖z‖ := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hbound := expectedSqEstimationError_le_of_adjoint_source μ S (div_pos hσ hzn)
    hR fTrue z hsource hη hmean henergy
  have hbalance : σ / ‖z‖ * ‖z‖ ^ 2 + σ ^ 2 / (σ / ‖z‖) = 2 * σ * ‖z‖ := by
    field_simp [hzn.ne', hσ.ne']
    ring
  rw [hbalance] at hbound
  exact hbound.trans (le_add_of_nonneg_left (sq_nonneg _))

end TsvdEstimation
