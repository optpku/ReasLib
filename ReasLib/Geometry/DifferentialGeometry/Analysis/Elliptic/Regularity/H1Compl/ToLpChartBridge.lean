/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.L2
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.MeasurablePullback
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.WithDensity


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace H1ComplToLpChartBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
@[deprecated_arg hp_one _hp_one (since := "2026-12-15"),
  deprecated_arg hp_top _hp_top (since := "2026-12-15")]
theorem eLpNorm_chartPushed_chartPulledWeightedMeasure_restrict_le
    (g : SmoothRiemannianMetric I M) (α : M)
    {p : ℝ≥0∞} (_hp_one : 1 ≤ p) (_hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : M → ℝ}, Measurable u →
      eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u) p
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal C *
            eLpNorm u p (riemannianVolumeMeasure (I := I) (M := M) g) := by
  refine ⟨1, one_pos, fun {u} hu => ?_⟩
  rw [ENNReal.ofReal_one, one_mul]
  exact eLpNorm_chartPushed_weighted_le g α (chartAtlasPOU I M) hu p

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushed_memLp_chartPulledWeightedMeasure_restrict_of_memLp
    (g : SmoothRiemannianMetric I M) (α : M)
    {u : M → ℝ} (hu_meas : Measurable u)
    (hu_memLp : MemLp u 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    MemLp
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) := by
  exact lt_of_le_of_lt (eLpNorm_chartPushed_weighted_le g α (chartAtlasPOU I M) hu_meas 2)
    hu_memLp.eLpNorm_lt_top

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushed_tendsto_chartPulledWeightedMeasure
    (g : SmoothRiemannianMetric I M) (α : M)
    {u : ℕ → M → ℝ} {u_lim : M → ℝ}
    (hu_meas : ∀ n, Measurable (u n)) (hu_lim_meas : Measurable u_lim)
    (h_tendsto : Filter.Tendsto
      (fun n => eLpNorm (fun x => u n x - u_lim x) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n => eLpNorm
        (fun y =>
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α (u n) y -
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u_lim y) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tendsto
    (fun _ => zero_le) fun n => ?_
  simp only [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed, ← mul_sub]
  exact eLpNorm_chartPushed_weighted_le g α (chartAtlasPOU I M)
      ((hu_meas n).sub hu_lim_meas) 2

end H1ComplToLpChartBridge
end Laplacian
end Analysis
end DifferentialGeometry
