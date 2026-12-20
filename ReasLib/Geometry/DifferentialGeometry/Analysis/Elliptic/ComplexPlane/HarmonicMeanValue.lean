/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Complex.CircleMean
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

open MeasureTheory InnerProductSpace

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The sharp disk estimate, attained by constant maps. -/
theorem harmonic_norm_sq_le_disk_average
    {f : ℂ → F} {x : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : HarmonicOnNhd f (Metric.closedBall x R)) :
    ‖f x‖ ^ 2 ≤ (1 / (Real.pi * R ^ 2)) * ∫ y in Metric.closedBall x R, ‖f y‖ ^ 2 := by
  have h := hf.measure_mul_norm_sq_le_integral_norm_sq
  rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR.le, ENNReal.coe_toReal] at h
  rw [one_div, le_inv_mul_iff₀ (by positivity)]
  rwa [mul_comm Real.pi]

theorem harmonic_norm_sq_le_integral_norm_sq
    {f : ℂ → F} {x : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : HarmonicOnNhd f (Metric.closedBall x R)) :
    ‖f x‖ ^ 2 ≤ (4 / (Real.pi * R ^ 2)) * ∫ y in Metric.closedBall x R, ‖f y‖ ^ 2 := by
  refine (harmonic_norm_sq_le_disk_average hR hf).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    (integral_nonneg fun _ => sq_nonneg _)

end DifferentialGeometry.Analysis

end
