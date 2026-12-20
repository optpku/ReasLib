/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.LpSpace.Nemytskii
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem timeL2_coeFn_ae_eq_of_eq
    {T : ℝ} {X : Type*} [NormedAddCommGroup X] {f g : timeL2 X T} (h : f = g) :
    ⇑f =ᵐ[timeMeasure T] ⇑g := by
  cases h
  exact Filter.EventuallyEq.rfl

theorem timeL2_norm_le_of_ae_mixed_bound
    {T : ℝ} {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z] (h : timeL2 X T) (p : timeL2 Y T) (q : timeL2 Z T) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ᵐ t ∂(timeMeasure T), ‖h t‖ ≤ A * ‖p t‖ + B * ‖q t‖) :
    ‖h‖ ≤ A * ‖p‖ + B * ‖q‖ := by
  exact Lp.norm_le_mul_add_mul_of_ae hA hB hbound

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end
