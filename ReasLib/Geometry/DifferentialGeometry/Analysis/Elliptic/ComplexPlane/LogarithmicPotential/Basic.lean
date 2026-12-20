/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.SpecialFunctions.Pow.LocalIntegrability
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

open Set MeasureTheory Filter
open scoped Topology Convolution ContDiff

namespace DifferentialGeometry.Analysis

theorem abs_log_le_self_add_inv {r : ℝ} (hr : 0 ≤ r) : |Real.log r| ≤ r + r⁻¹ :=
  Real.abs_log_le_self_add_inv hr

theorem locallyIntegrable_log_norm_complex :
    LocallyIntegrable (fun z : ℂ => Real.log ‖z‖) volume :=
  MeasureTheory.locallyIntegrable_log_norm

def logarithmicPotential (κ : ℂ → ℝ) (z : ℂ) : ℝ :=
  -(1 / (2 * Real.pi)) * ∫ w : ℂ, κ w * Real.log ‖z - w‖

theorem contDiff_logarithmicPotential {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ) :
    ContDiff ℝ ∞ (logarithmicPotential κ) := by
  have h := hc.contDiff_convolution_left (μ := (volume : Measure ℂ))
    (ContinuousLinearMap.mul ℝ ℝ) hκ
    locallyIntegrable_log_norm_complex
  exact contDiff_const.mul h

end DifferentialGeometry.Analysis
