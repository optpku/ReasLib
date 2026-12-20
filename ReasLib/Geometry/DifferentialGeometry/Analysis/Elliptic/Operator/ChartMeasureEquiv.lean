/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.MetricExtension
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Support
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff ENNReal Matrix BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartMeasureEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem integral_riemannianVolumeMeasure_eq_modelHaar_chartTarget_of_hasCompactSupport
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y in (extChartAt I α).target,
        chartDensity g α ((extChartAt I α).symm y) *
          f ((extChartAt I α).symm y)
        ∂(modelHaar (E := E)) := by
  classical
  have hf_int := integrable_chartLocalMeasure_of_compactSupport_subset_chartSource
    (I := I) (M := M) g α hf_cont hf_cs hf_support
  have h_step1 :=
    (integrable_riemannianVolumeMeasure_and_integral_eq_chartLocalMeasure
      (I := I) (M := M) g α hf_int hf_cs hf_support).2
  rw [h_step1]
  exact integral_chartLocalMeasure (I := I) (M := M) g α f hf_cont.measurable

theorem integral_riemannianVolumeMeasure_eq_modelHaar_chartTarget
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y in (extChartAt I α).target,
        chartDensity g α ((extChartAt I α).symm y) *
          f ((extChartAt I α).symm y)
        ∂(modelHaar (E := E)) :=
  integral_riemannianVolumeMeasure_eq_modelHaar_chartTarget_of_hasCompactSupport
    (I := I) (M := M) g α hf_cont (HasCompactSupport.of_compactSpace f) hf_support

theorem integral_riemannianVolumeMeasure_eq_modelHaar_chartTarget_indicator_of_hasCompactSupport
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y,
        chartDensity g α ((extChartAt I α).symm y) *
          f ((extChartAt I α).symm y) *
          Set.indicator (extChartAt I α).target (fun _ => (1 : ℝ)) y
        ∂(modelHaar (E := E)) := by
  rw [integral_riemannianVolumeMeasure_eq_modelHaar_chartTarget_of_hasCompactSupport
    g α hf_cont hf_cs hf_support, ← integral_indicator (measurableSet_extChartAt_target (I := I) α)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ (extChartAt I α).target <;>
    simp only [Set.indicator, hy, ite_true, ite_false, mul_one, mul_zero]

theorem integral_riemannianVolumeMeasure_eq_modelHaar_chartTarget_indicator
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y,
        chartDensity g α ((extChartAt I α).symm y) *
          f ((extChartAt I α).symm y) *
          Set.indicator (extChartAt I α).target (fun _ => (1 : ℝ)) y
        ∂(modelHaar (E := E)) := by
  exact integral_riemannianVolumeMeasure_eq_modelHaar_chartTarget_indicator_of_hasCompactSupport
    (I := I) (M := M) g α hf_cont (HasCompactSupport.of_compactSpace f) hf_support

theorem integral_riemannianVolumeMeasure_eq_euclidean_chartTarget_of_hasCompactSupport
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        ∂(MeasureTheory.Measure.map (toEuclidean : E → EuclN)
            (modelHaar (E := E))) := by
  rw [integral_riemannianVolumeMeasure_eq_modelHaar_chartTarget_of_hasCompactSupport
    g α hf_cont hf_cs hf_support, map_toEuclidean_modelHaar_eq_volume]
  have hm := DifferentialGeometry.Analysis.Sobolev.Chart.measurePreserving_chartTargetEuclid
    (I := I) α
  exact (hm.integral_comp (toEuclidean (E := E)).symm.toHomeomorph.measurableEmbedding
    (fun y ↦ chartDensity g α ((extChartAt I α).symm y) * f ((extChartAt I α).symm y))).symm

theorem integral_riemannianVolumeMeasure_eq_euclidean_chartTarget
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        ∂(MeasureTheory.Measure.map (toEuclidean : E → EuclN)
            (modelHaar (E := E))) :=
  integral_riemannianVolumeMeasure_eq_euclidean_chartTarget_of_hasCompactSupport
    (I := I) (M := M) g α hf_cont (HasCompactSupport.of_compactSpace f) hf_support

theorem integral_riemannianVolumeMeasure_eq_euclidean_chartTarget_indicator_of_hasCompactSupport
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y,
        densityOnEuclid (I := I) g α y *
          f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          Set.indicator (chartTargetEuclid (I := I) (M := M) α)
            (fun _ => (1 : ℝ)) y
        ∂(MeasureTheory.Measure.map (toEuclidean : E → EuclN)
            (modelHaar (E := E))) := by
  rw [integral_riemannianVolumeMeasure_eq_euclidean_chartTarget_of_hasCompactSupport
    g α hf_cont hf_cs hf_support, ← integral_indicator (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_measurableSet (I := I) α)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ chartTargetEuclid (I := I) α <;>
    simp only [Set.indicator, hy, ite_true, ite_false, mul_one, mul_zero]

theorem integral_riemannianVolumeMeasure_eq_euclidean_chartTarget_indicator
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y,
        densityOnEuclid (I := I) g α y *
          f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          Set.indicator (chartTargetEuclid (I := I) (M := M) α)
            (fun _ => (1 : ℝ)) y
        ∂(MeasureTheory.Measure.map (toEuclidean : E → EuclN)
            (modelHaar (E := E))) := by
  exact integral_riemannianVolumeMeasure_eq_euclidean_chartTarget_indicator_of_hasCompactSupport
    (I := I) (M := M) g α hf_cont (HasCompactSupport.of_compactSpace f) hf_support

end ChartMeasureEquiv
end Laplacian
end Analysis
end DifferentialGeometry
