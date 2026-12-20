/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Measure.Haar.Affine

open MeasureTheory Set

namespace DifferentialGeometry.Analysis

theorem integral_comp_affineEquiv
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ᴬ[ℝ] F) (μ : Measure E) (ν : Measure F)
    [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν] (Ω : Set F) (f : F → G) :
    (∫ x in e ⁻¹' Ω, f (e x) ∂μ) =
      Measure.addHaarScalarFactor (μ.map e) ν • ∫ y in Ω, f y ∂ν := by
  exact Measure.setIntegral_preimage_affineEquiv e μ ν Ω f

end DifferentialGeometry.Analysis
