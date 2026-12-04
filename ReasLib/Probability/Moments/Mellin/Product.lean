/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.Moments.Mellin.Uniqueness
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Mellin transforms of independent products

The Mellin transform of a product of independent nonnegative random variables
factors into the transforms of their laws at every real order. Equality in law
of `X * Z` and `Y * Z` then implies equality in law of `X` and `Y` when
`Z` is independent of each, is positive with positive probability, and
`X * Z` has a finite Mellin moment of some positive order.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- At every real order, the Mellin transform of the law of the product of two independent
measurable nonnegative functions on a probability space is the product of the Mellin transforms of their laws. -/
theorem mellinTransform_map_mul_eq [IsProbabilityMeasure μ]
    {U V : Ω → NNReal} (hU : Measurable U) (hV : Measurable V)
    (hUV_indep : IndepFun U V μ) {t : ℝ} :
    mellinTransform (μ.map (U * V)) t =
      mellinTransform (μ.map U) t * mellinTransform (μ.map V) t := by
  rw [mellinTransform_map μ (U * V) (hU.mul hV).aemeasurable t,
    mellinTransform_map μ U hU.aemeasurable t, mellinTransform_map μ V hV.aemeasurable t]
  have hkernel_meas : Measurable (fun x : NNReal ↦ (x : ℝ≥0∞) ^ t) :=
    (ENNReal.continuous_rpow_const.comp ENNReal.continuous_coe).measurable
  have hpow_indep :
      IndepFun (fun ω ↦ (U ω : ℝ≥0∞) ^ t) (fun ω ↦ (V ω : ℝ≥0∞) ^ t) μ :=
    hUV_indep.comp hkernel_meas hkernel_meas
  simpa only [Pi.mul_apply, Function.comp_apply, ENNReal.coe_mul, ENNReal.coe_mul_rpow] using
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (hkernel_meas.comp hU) (hkernel_meas.comp hV) hpow_indep

/-- A finite product with an infinite right factor has left factor zero. -/
private lemma eq_zero_of_mul_top_lt_top {a b : ℝ≥0∞} (hprod : a * b < ∞) (hb_top : b = ∞) :
    a = 0 := by
  by_contra ha
  apply hprod.ne
  rw [hb_top, ENNReal.mul_top ha]

/-- A finite product with a strictly positive right factor has a finite left factor. -/
private lemma lt_top_of_mul_lt_top_of_pos {a b : ℝ≥0∞} (hprod : a * b < ∞)
    (hb_pos : 0 < b) : a < ∞ :=
  ENNReal.lt_top_of_mul_ne_top_left hprod.ne hb_pos.ne'

/-- Let `X`, `Y`, and `Z` be measurable nonnegative random variables with `Z` independent of each
of `X` and `Y`. If `Z` is strictly positive with positive probability and `X * Z` has a finite
Mellin moment of some positive order, then equality in law of `X * Z` and `Y * Z` implies
equality in law of `X` and `Y`. -/
theorem identDistrib_of_mul_right_of_indepFun [IsProbabilityMeasure μ] {X Y Z : Ω → NNReal}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXZ_indep : IndepFun X Z μ)
    (hYZ_indep : IndepFun Y Z μ)
    (hZ_pos : 0 < μ (Z ⁻¹' Set.Ioi 0))
    (h_mellin : ∃ s : ℝ, 0 < s ∧ mellinTransform (μ.map (X * Z)) s < ∞)
    (h_mul : IdentDistrib (X * Z) (Y * Z) μ μ) :
    IdentDistrib X Y μ μ := by
  rcases h_mellin with ⟨s₀, hs₀_pos, hXZ_s₀_lt_top⟩
  have hmul_eq (t : ℝ) :
      mellinTransform (μ.map X) t * mellinTransform (μ.map Z) t =
        mellinTransform (μ.map Y) t * mellinTransform (μ.map Z) t := by
    rw [← mellinTransform_map_mul_eq hX hZ hXZ_indep,
      ← mellinTransform_map_mul_eq hY hZ hYZ_indep, h_mul.map_eq]
  rw [mellinTransform_map_mul_eq hX hZ hXZ_indep] at hXZ_s₀_lt_top
  by_cases hZ_s₀_top : mellinTransform (μ.map Z) s₀ = ∞
  · -- An infinite moment of Z forces both X and Y to vanish almost surely.
    have hYZ_s₀_lt_top :
        mellinTransform (μ.map Y) s₀ * mellinTransform (μ.map Z) s₀ < ∞ :=
      hmul_eq s₀ ▸ hXZ_s₀_lt_top
    have hX_s₀_zero := eq_zero_of_mul_top_lt_top hXZ_s₀_lt_top hZ_s₀_top
    have hY_s₀_zero := eq_zero_of_mul_top_lt_top hYZ_s₀_lt_top hZ_s₀_top
    rw [mellinTransform_map μ X hX.aemeasurable s₀] at hX_s₀_zero
    rw [mellinTransform_map μ Y hY.aemeasurable s₀] at hY_s₀_zero
    have hX_ae_zero : X =ᵐ[μ] 0 := by
      have hzero := ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero hs₀_pos.le
        hX.aemeasurable.coe_nnreal_ennreal hX_s₀_zero
      filter_upwards [hzero] with ω hω
      exact ENNReal.coe_eq_zero.mp hω
    have hY_ae_zero : Y =ᵐ[μ] 0 := by
      have hzero := ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero hs₀_pos.le
        hY.aemeasurable.coe_nnreal_ennreal hY_s₀_zero
      filter_upwards [hzero] with ω hω
      exact ENNReal.coe_eq_zero.mp hω
    exact (IdentDistrib.of_ae_eq hX.aemeasurable hX_ae_zero).trans
      (IdentDistrib.of_ae_eq hY.aemeasurable hY_ae_zero).symm
  · -- A finite positive moment of Z can be canceled throughout the positive interval.
    have hX_s₀_lt_top := lt_top_of_mul_lt_top_of_pos hXZ_s₀_lt_top
      (mellinTransform_map_pos hZ hs₀_pos hZ_pos)
    have hXY_eq : ∀ t ∈ Set.Icc (0 : ℝ) s₀,
        mellinTransform (μ.map X) t = mellinTransform (μ.map Y) t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [mellinTransform_map μ X hX.aemeasurable 0,
          mellinTransform_map μ Y hY.aemeasurable 0]
        simp only [ENNReal.rpow_zero]
      · have hZ_t_lt_top :=
          @mellinTransform_lt_top_of_le_exponent (μ.map Z)
            (μ.isProbabilityMeasure_map hZ.aemeasurable) t s₀ ht.1 ht.2
            (lt_top_iff_ne_top.mpr hZ_s₀_top)
        have hZ_t_pos := mellinTransform_map_pos hZ ht_pos hZ_pos
        exact (ENNReal.mul_left_inj hZ_t_pos.ne' hZ_t_lt_top.ne).mp (hmul_eq t)
    refine ⟨hX.aemeasurable, hY.aemeasurable, ?_⟩
    exact @measure_eq_of_mellinTransform_eqOn_Icc (μ.map X) (μ.map Y)
      (μ.isProbabilityMeasure_map hX.aemeasurable) (μ.isProbabilityMeasure_map hY.aemeasurable)
      s₀ s₀ hs₀_pos hs₀_pos hX_s₀_lt_top hXY_eq

end ProbabilityTheory
