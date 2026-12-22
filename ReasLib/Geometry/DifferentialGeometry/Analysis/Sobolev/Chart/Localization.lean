/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.Basic

/-! # Localization of a partition of unity in Euclidean coordinates -/

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def chartCutoffSupport
    [T2Space M] [SigmaCompactSpace M] (α : M) : Set EuclN :=
  toEuclidean '' ((extChartAt I α) ''
    (tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) : M → ℝ)))

open DifferentialGeometry.Integral.Measure in
lemma chartAtlasPOU_eq_zero_off_chartCutoffSupport
    [T2Space M] [SigmaCompactSpace M] (α : M) (y : EuclN)
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α)
    (hy_off : y ∉ chartCutoffSupport (I := I) (M := M) α) :
    (chartAtlasPOU I M α : M → ℝ)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) = 0 := by
  obtain ⟨z, hz, rfl⟩ := hy
  rw [ContinuousLinearEquiv.symm_apply_apply]
  by_contra h
  apply hy_off
  have hs : (extChartAt I α).symm z ∈
      tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
    subset_tsupport _ h
  exact ⟨z, ⟨_, hs, (extChartAt I α).right_inv hz⟩, rfl⟩

lemma chartCutoffSupport_isCompact
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] (α : M) :
    IsCompact (chartCutoffSupport (I := I) (M := M) α) := by
  set Tα : Set M := tsupport
    ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) : M → ℝ) with hTα_def
  have hTα_compact : IsCompact Tα := (isClosed_tsupport _).isCompact
  have hTα_chart_source : Tα ⊆ (chartAt H α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α
  have hTα_ext_source : Tα ⊆ (extChartAt I α).source := by
    intro x hx
    rw [extChartAt_source]
    exact hTα_chart_source hx
  have hcont_ext : ContinuousOn (extChartAt I α) Tα :=
    (continuousOn_extChartAt α).mono hTα_ext_source
  have hImage_ext_compact : IsCompact ((extChartAt I α) '' Tα) :=
    hTα_compact.image_of_continuousOn hcont_ext
  exact hImage_ext_compact.image (toEuclidean (E := E)).continuous

lemma chartCutoffSupport_measurableSet
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] (α : M) :
    MeasurableSet (chartCutoffSupport (I := I) (M := M) α) :=
  (chartCutoffSupport_isCompact (I := I) α).measurableSet

lemma chartTarget_sdiff_cutoff_isOpen
    [I.Boundaryless] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] (α : M) :
    IsOpen (chartTargetEuclid (I := I) α \ chartCutoffSupport (I := I) α) :=
  (chartTargetEuclid_isOpen (I := I) α).sdiff (chartCutoffSupport_isCompact (I := I) α).isClosed

lemma chartCutoffSupport_subset_target
    [T2Space M] [SigmaCompactSpace M] (α : M) :
    chartCutoffSupport (I := I) (M := M) α ⊆
      chartTargetEuclid (I := I) (M := M) α := by
  intro y hy
  unfold chartCutoffSupport at hy
  obtain ⟨z, ⟨x, hx_support, hxz⟩, hzy⟩ := hy
  have hx_chart : x ∈ (chartAt H α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α hx_support
  have hx_ext : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source]; exact hx_chart
  have hz_target : z ∈ (extChartAt I α).target := by
    rw [← hxz]; exact (extChartAt I α).map_source hx_ext
  exact ⟨z, hz_target, hzy⟩

lemma chartPushed_eq_zero_off_chartCutoffSupport
    [T2Space M] [SigmaCompactSpace M] (α : M) (u : M → ℝ) {y : EuclN}
    (hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α)
    (hy_off : y ∉ chartCutoffSupport (I := I) (M := M) α) :
    chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y = 0 :=
  chartPushed_support_subset_compact_in_target (I := I) (M := M) α u y
    hy_target hy_off

/-- All chart representatives vanish off the same compact set, independently
of the function being localized. -/
lemma chartPushed_ae_zero_off [I.Boundaryless] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] (α : M) (u : M → ℝ)
    {K : Set EuclN} (hK : chartCutoffSupport (I := I) (M := M) α ⊆ K) :
    chartPushed (I := I) (M := M) (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u
      =ᵐ[(volume : Measure EuclN).restrict (chartTargetEuclid (I := I) (M := M) α \ K)] 0 := by
  refine Filter.EventuallyEq.filter_mono ?_ (ae_mono (Measure.restrict_mono
    (sdiff_subset_sdiff_right hK) le_rfl))
  rw [Filter.EventuallyEq]
  apply ae_restrict_of_forall_mem
  · exact (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet.diff
      (chartCutoffSupport_isCompact (I := I) (M := M) α).measurableSet
  · exact fun y hy => chartPushed_eq_zero_off_chartCutoffSupport α u hy.1 hy.2

end Chart
end Sobolev
end Analysis
end DifferentialGeometry

end
