/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Integral.Bilinear

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem AEStronglyMeasurable.clm_apply_of_apply_aestronglyMeasurable
    {P X Y : Type*} [MeasurableSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ : Measure P} (A : P → X →L[ℝ] Y)
    (hA : ∀ x, AEStronglyMeasurable (fun p => A p x) μ)
    (u : P → X) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun p => A p (u p)) μ := by
  exact aestronglyMeasurable_apply_of_ae_continuous (F := fun p => A p) hA
    (Eventually.of_forall fun p => (A p).continuous) hu

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
