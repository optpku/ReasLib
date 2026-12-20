/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Sobolev.Translation
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.Approximation

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem eLpNorm_translate_sub_le_smul_eLpNorm_fderiv
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (h : E) :
    eLpNorm (fun x => φ x - φ (x - h)) p volume ≤
      ENNReal.ofReal ‖h‖ *
        eLpNorm (fun x => ‖fderiv ℝ φ x‖) p volume := by
  have hu := hφ.of_le (m := 1) (by simp)
  have hd := hu.continuous_fderiv one_ne_zero
  change eLpNorm (φ - fun x => φ (x - h)) p volume ≤ _
  rw [eLpNorm_sub_comm, eLpNorm_norm _ hd.aestronglyMeasurable]
  simpa only [norm_neg] using! hu.eLpNorm_translate_sub_le (μ := volume) hp_one hp_top (-h)

end DifferentialGeometry.Analysis.Sobolev
