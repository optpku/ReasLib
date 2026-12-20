/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Integral.PowerMean

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem norm_setAverage_sub_const_sq_le {s : Set X} {f : X → F}
    (hs : 0 < μ.real s) (hf : MemLp f 2 (μ.restrict s)) (m : F) :
    ‖(⨍ x in s, f x ∂μ) - m‖ ^ 2 ≤
      (μ.real s)⁻¹ * ∫ x in s, ‖f x - m‖ ^ 2 ∂μ := by
  exact hf.norm_setAverage_sub_const_sq_le hs m

theorem norm_setAverage_sub_setAverage_sq_le {s t : Set X} {f : X → F}
    (hst : s ⊆ t) (hs : 0 < μ.real s) (ht : μ t ≠ ∞)
    (hf : MemLp f 2 (μ.restrict t)) :
    ‖(⨍ x in s, f x ∂μ) - (⨍ x in t, f x ∂μ)‖ ^ 2 ≤
      (μ.real s)⁻¹ * ∫ x in t, ‖f x - ⨍ y in t, f y ∂μ‖ ^ 2 ∂μ := by
  exact hf.norm_setAverage_sub_setAverage_sq_le hst hs ht

end DifferentialGeometry.Analysis

end
