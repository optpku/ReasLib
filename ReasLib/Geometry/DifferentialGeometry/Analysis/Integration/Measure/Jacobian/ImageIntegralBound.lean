/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.Jacobian

/-! # Weighted area bounds with a target chart -/

open MeasureTheory MeasureTheory.Measure Set Module
open scoped ENNReal NNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
  {s : Set E} {f : E → E} {f' : E → E →L[ℝ] E}

theorem image_lintegral_le
    (hs : MeasurableSet s) (hf : Measurable f)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    {w : E → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ y in f '' s, w y ∂μ ≤
      ∫⁻ x in s, w (f x) * ENNReal.ofReal |(f' x).det| ∂μ := by
  have h := lintegral_mono' (addHaar_le_map_withDensity_abs_det_fderiv μ hs hf') (le_refl w)
  rw [lintegral_map hw hf, lintegral_withDensity_eq_lintegral_mul₀ (g := fun x => w (f x))
    (aemeasurable_ofReal_abs_det_fderivWithin μ hs hf') (hw.comp hf).aemeasurable] at h
  simpa only [Pi.mul_apply, mul_comm] using h

/-- A chart only integrates over its target. For arbitrary maps the image
indicator gives an upper bound. Injectivity makes the image measurable and
the same expression gives exact change of variables. -/
theorem image_indicator_lintegral_area
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (w : E → ℝ≥0∞) {T : Set E} (ht : f '' s ⊆ T) :
    let lhs := ∫⁻ y in T, (f '' s).indicator w y ∂μ
    let rhs := ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * w (f x) ∂μ
    lhs ≤ rhs ∧ (InjOn f s → lhs = rhs) := by
  constructor
  · exact (setLIntegral_le_lintegral T _).trans ((lintegral_indicator_le _ _).trans
      (lintegral_image_le_lintegral_abs_det_fderiv_mul μ hs hd w))
  · intro hi
    rw [setLIntegral_indicator (measurable_image_of_fderivWithin hs hd hi),
      inter_eq_left.mpr ht]
    exact lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs hd hi w

end MeasureTheory
