/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Ball
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Distance.Ball


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure MeasureTheory
open scoped Manifold ContDiff ENNReal


def localDoublingFactor (n : ℕ) (a : ℝ) : ℝ :=
  hyperbolicRadialVolume (Real.sqrt (a / ((n - 1 : ℕ) : ℝ))) (n - 1) 1 /
    hyperbolicRadialVolume (Real.sqrt (a / ((n - 1 : ℕ) : ℝ))) (n - 1) (1 / 2)

theorem one_le_localDoublingFactor (n : ℕ) (a : ℝ) :
    1 ≤ localDoublingFactor n a := by
  let q := Real.sqrt (a / ((n - 1 : ℕ) : ℝ))
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hden : 0 < hyperbolicRadialVolume q (n - 1) (1 / 2) :=
    hyperbolicRadialVolume_pos hq (by norm_num)
  apply (one_le_div hden).2
  change (∫ t in (0 : ℝ)..(1 / 2 : ℝ), hyperbolicDensity q (n - 1) t) ≤
    ∫ t in (0 : ℝ)..(1 : ℝ), hyperbolicDensity q (n - 1) t
  apply intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hyperbolicDensity_pos hq ht.1).le
  · exact (hyperbolicDen_continuous q (n - 1)).intervalIntegrable _ _

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
