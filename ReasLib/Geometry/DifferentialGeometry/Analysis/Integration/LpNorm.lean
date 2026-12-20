/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.LpSeminorm.Power
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Integration

noncomputable section

open MeasureTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem eLpNorm_two_sq_eq_lintegral_enorm_sq (f : α → ℝ)
    (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f 2 μ) ^ 2 = ∫⁻ x, (‖f x‖ₑ : ℝ≥0∞) ^ 2 ∂μ := by
  exact eLpNorm_two_pow_two hf

theorem integral_sq_eq_l2 {v : α → ℝ} (hv : MemLp v 2 μ) :
    (∫ x, v x ^ 2 ∂μ) = (eLpNorm v 2 μ).toReal ^ 2 := by
  exact hv.integral_sq_eq_eLpNorm_toReal_sq

variable {F ι : Type*} [SeminormedAddCommGroup F]

theorem eLpNorm_two_le_of_integral_norm_sq_le {f : α → F} (hf : MemLp f 2 μ)
    {S : ℝ} (hS : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ S) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt S) := by
  have hnorm : MemLp (fun x ↦ ‖f x‖) 2 μ :=
    hf.of_le_enorm hf.aestronglyMeasurable.norm
      (Filter.Eventually.of_forall fun x ↦ (enorm_norm (f x)).le)
  have heq : eLpNorm (fun x ↦ ‖f x‖) 2 μ = eLpNorm f 2 μ :=
    eLpNorm_congr_enorm_ae hnorm.aestronglyMeasurable hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ enorm_norm (f x))
  rw [← heq, hnorm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num [← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt hS

theorem eLpNorm_two_le_of_integral_sum_norm_sq_le
    {s : Finset ι} {f : ι → α → F} (hf : ∀ j ∈ s, MemLp (f j) 2 μ)
    {i : ι} (hi : i ∈ s) {S : ℝ}
    (hS : ∫ x, ∑ j ∈ s, ‖f j x‖ ^ 2 ∂μ ≤ S) :
    eLpNorm (f i) 2 μ ≤ ENNReal.ofReal (Real.sqrt S) := by
  apply eLpNorm_two_le_of_integral_norm_sq_le (hf i hi)
  have hnorm : ∀ j ∈ s, MemLp (fun x ↦ ‖f j x‖) 2 μ :=
    fun j hj ↦ (hf j hj).of_le_enorm (hf j hj).aestronglyMeasurable.norm
      (Filter.Eventually.of_forall fun x ↦ (enorm_norm (f j x)).le)
  have hsum : Integrable (fun x ↦ ∑ j ∈ s, ‖f j x‖ ^ 2) μ :=
    integrable_finsetSum s fun j hj ↦ (hnorm j hj).integrable_sq
  refine (integral_mono_ae (hnorm i hi).integrable_sq hsum ?_).trans hS
  exact Filter.Eventually.of_forall fun x ↦
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖f j x‖) hi

end

end DifferentialGeometry.Analysis.Integration
