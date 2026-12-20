/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.ChartHk.InteriorBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart.H2
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Approximation.Density.Smooth
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Density


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalIdentityIntegralForm
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.Analysis.Sobolev.Euclidean

section Localization

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable (g : SmoothRiemannianMetric I M) {u : H1Compl g} (h : u ∈ laplacianDomain g) (α : M)

lemma laplacianDomain_chart_ae :
    (chartBilinearH1ComplDataOfLaplacianDomain g α h).uChart =ᵐ[
      volume.restrict (chartTargetEuclid (I := I) α)]
      chartPushed (chartAtlasPOU I M) α (H1ComplToLp g u : M → ℝ) :=
  (ae_euclideanChartMeasure_iff g α).mp (chartPushedLpFromLp_coeFn g α (H1ComplToLp g u))

lemma laplacianDomain_chart_ae_zero :
    (chartBilinearH1ComplDataOfLaplacianDomain g α h).uChart =ᵐ[volume.restrict
      (chartTargetEuclid (I := I) α \ chartCutoffSupport (I := I) α)] 0 :=
  ((laplacianDomain_chart_ae g h α).filter_mono (ae_mono
    (Measure.restrict_mono sdiff_subset le_rfl))).trans (chartPushed_ae_zero_off α _ Subset.rfl)


include h in
/-- The second-order interior estimate, transferred to every chart. -/
theorem laplacianDomain_memWkpChart_two :
    MemWkpChart (I := I) 2 2 (H1ComplToLp g u : M → ℝ) := by
  intro α
  obtain ⟨_, _, hest⟩ := ChartBilinearH1ComplData.estimate_of_ae_zero_off g α
    (chartCutoffSupport_isCompact α) (chartCutoffSupport_subset_target α)
  exact (MemWkp_congr_ae (by norm_num) (chartTargetEuclid_isOpen (I := I) α)
    (laplacianDomain_chart_ae g h α)).mp
    (hest (chartBilinearH1ComplDataOfLaplacianDomain g α h)
      (laplacianDomain_chart_ae_zero g h α)).1

end Localization

end Laplacian
end Analysis
end DifferentialGeometry

end
