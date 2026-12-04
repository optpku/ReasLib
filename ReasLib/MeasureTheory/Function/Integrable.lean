/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Positive integrable functions and geometric means

Every σ-finite measure admits a real integrable function that is
strictly positive almost everywhere. The weighted geometric mean of
two almost everywhere nonnegative integrable real functions is also
integrable for weights in `[0, 1]`, by the weighted arithmetic–geometric
mean inequality.
-/

public section

open scoped MeasureTheory

namespace MeasureTheory

universe u

/-- For a σ-finite measure `μ`, there exists a real-valued integrable function that is
strictly positive `μ`-almost everywhere. -/
theorem exists_integrable_pos_ae {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [SigmaFinite μ] : ∃ h : Ω → ℝ, Integrable h μ ∧ ∀ᵐ ω ∂μ, 0 < h ω := by
  -- A measurable, everywhere-positive `ℝ≥0`-valued witness with finite integral
  -- gives a real-valued integrable function by coercion.
  obtain ⟨g, hg_pos, hg_meas, hg_int_lt⟩ :=
    exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have hg_int_ne_top : ∫⁻ ω, g ω ∂μ ≠ ⊤ :=
    ne_of_lt <| hg_int_lt.trans_le le_top
  refine ⟨fun ω ↦ (g ω : ℝ), ?_, ?_⟩
  · simpa only [ENNReal.coe_toReal] using
      integrable_toReal_of_lintegral_ne_top hg_meas.coe_nnreal_ennreal.aemeasurable hg_int_ne_top
  · exact ae_of_all μ fun ω ↦ by
      exact_mod_cast hg_pos ω

/-- For `α ∈ [0, 1]`, the weighted geometric mean of two integrable, almost everywhere
nonnegative real functions is integrable under the same measure. Weighted AM–GM bounds it
by the corresponding weighted arithmetic mean. -/
theorem integrable_weightedGeometricMean {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {X Y : Ω → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hX : Integrable X P) (hY : Integrable Y P)
    (hX_nonneg : 0 ≤ᵐ[P] X) (hY_nonneg : 0 ≤ᵐ[P] Y) :
    Integrable (fun ω ↦ (X ω).rpow α * (Y ω).rpow (1 - α)) P := by
  have h1α0 : 0 ≤ 1 - α := sub_nonneg.2 hα1
  have hdom :
      ∀ᵐ ω ∂P, (X ω).rpow α * (Y ω).rpow (1 - α) ≤ α * X ω + (1 - α) * Y ω := by
    filter_upwards [hX_nonneg, hY_nonneg] with ω hXω hYω
    exact Real.geom_mean_le_arith_mean2_weighted hα0 h1α0 hXω hYω (by linarith)
  have hnonneg :
      ∀ᵐ ω ∂P, 0 ≤ (X ω).rpow α * (Y ω).rpow (1 - α) := by
    filter_upwards [hX_nonneg, hY_nonneg] with ω hXω hYω
    exact mul_nonneg (Real.rpow_nonneg hXω _) (Real.rpow_nonneg hYω _)
  have hsum_int :
      Integrable (fun ω ↦ α * X ω + (1 - α) * Y ω) P :=
    (hX.const_mul α).add (hY.const_mul (1 - α))
  have hX_rpow :
      AEStronglyMeasurable (fun ω ↦ (X ω).rpow α) P :=
    (Real.continuous_rpow_const hα0).comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hY_rpow :
      AEStronglyMeasurable (fun ω ↦ (Y ω).rpow (1 - α)) P :=
    (Real.continuous_rpow_const h1α0).comp_aestronglyMeasurable hY.aestronglyMeasurable
  -- The weighted geometric mean is nonnegative, so the pointwise AM-GM bound also bounds its norm.
  refine Integrable.mono' hsum_int ?_ ?_
  · exact hX_rpow.mul hY_rpow
  · filter_upwards [hdom, hnonneg, hX_nonneg, hY_nonneg] with ω hω hω_nonneg hXω hYω
    have hXω_nonneg : 0 ≤ (X ω).rpow α := Real.rpow_nonneg hXω α
    have hYω_nonneg : 0 ≤ (Y ω).rpow (1 - α) := Real.rpow_nonneg hYω (1 - α)
    calc
      ‖(X ω).rpow α * (Y ω).rpow (1 - α)‖
          = |(X ω).rpow α| * |(Y ω).rpow (1 - α)| := by
              rw [Real.norm_eq_abs, abs_mul]
      _ = (X ω).rpow α * (Y ω).rpow (1 - α) := by
            rw [abs_of_nonneg hXω_nonneg, abs_of_nonneg hYω_nonneg]
      _ ≤ α * X ω + (1 - α) * Y ω := hω

end MeasureTheory
