/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Measure
open DifferentialGeometry DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem chartLocalMeasure_absolutelyContinuous_riemannianVolumeMeasure
    [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M) (α : M) :
    chartLocalMeasure g α ≪ riemannianVolumeMeasure I M g := by
  exact Measure.absolutelyContinuous_of_le (chartLocalMeasure_le_riemannianVolumeMeasure g α)

theorem ae_extChartAt_symm_of_riemannianVolumeMeasure
    [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M) (α : M)
    {P : M → Prop} (hP : ∀ᵐ x ∂riemannianVolumeMeasure I M g, P x) :
    ∀ᵐ y ∂(modelHaar (E := E)).restrict (extChartAt I α).target,
      P ((extChartAt I α).symm y) := by
  have hlocal : ∀ᵐ x ∂chartLocalMeasure g α, P x :=
    (chartLocalMeasure_absolutelyContinuous_riemannianVolumeMeasure g α).ae_le hP
  exact ae_extChartAt_symm_of_chartLocalMeasure g α hlocal

theorem riemannianVolumeMeasure_eq_zero_of_chart_preimages
    [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M)
    {S : Set M} (hS : MeasurableSet S)
    (hchart : ∀ α : M, modelHaar (E := E)
      ((extChartAt I α).symm ⁻¹' S ∩ (extChartAt I α).target) = 0) :
    riemannianVolumeMeasure I M g S = 0 := by
  have hlocal (α : M) : chartLocalMeasure g α S = 0 := by
    exact (chartLocalMeasure_apply_eq_zero_iff g α hS).mpr (hchart α)
  rw [riemannianVolumeMeasure_def, riemannianMeasure_def,
    Measure.sum_apply_eq_zero' hS]
  intro α
  exact (withDensity_absolutelyContinuous (chartLocalMeasure g α)
    (fun x : M => ENNReal.ofReal (chartAtlasPOU I M α x))) (hlocal α)

end DifferentialGeometry.Geometry.Measure
