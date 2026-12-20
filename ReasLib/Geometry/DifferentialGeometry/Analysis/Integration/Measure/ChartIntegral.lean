/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Family.Decomposition

noncomputable section

open Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

@[deprecated_arg hf _hf (since := "2026-12-15")]
theorem integral_riemannianVolumeMeasure_eq_chartLocalMeasure_of_tsupport_subset
    {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
    [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M) (alpha : M)
    {f : M → F} (_hf : HasCompactSupport f) (hs : tsupport f ⊆ (chartAt H alpha).source) :
    ∫ x, f x ∂riemannianVolumeMeasure (I := I) (M := M) g =
      ∫ x, f x ∂chartLocalMeasure g alpha := by
  exact integral_riemannianVolumeMeasure_eq_chartLocalMeasure_of_support g alpha
    fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hs h)

theorem integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset
    [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M) (alpha : M)
    {f : M → Real} (hf : HasCompactSupport f) (hs : tsupport f ⊆ (chartAt H alpha).source)
    (hm : AEStronglyMeasurable f (chartLocalMeasure g alpha)) :
    ∫ x, f x ∂riemannianVolumeMeasure (I := I) (M := M) g =
      ∫ y in (extChartAt I alpha).target,
        chartDensity g alpha ((extChartAt I alpha).symm y) * f ((extChartAt I alpha).symm y)
        ∂modelHaar := by
  rw [integral_riemannianVolumeMeasure_eq_chartLocalMeasure_of_tsupport_subset g alpha hf hs]
  exact integral_chart_ae g alpha f hm

end DifferentialGeometry.Integral.Measure
