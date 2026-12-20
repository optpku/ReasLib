/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Calculus.ContDiff.Support
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison

/-! # Linear and smooth pushforward of scalar functions in a chart -/

open Bundle Manifold Set Filter Function
open scoped Manifold Topology ContDiff

noncomputable section

namespace DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Transport a scalar field to chart coordinates and extend by zero. -/
def chartPushedRawLinear (I : ModelWithCorners ℝ E H) (α : M) :
    (M → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ where
  toFun := chartPushedRaw I α
  map_add' u v := by
    funext y
    by_cases hy : y ∈ chartTargetEuclid (I := I) α
    · simp only [Pi.add_apply, chartPushedRaw_apply_of_mem _ _ hy]
    · simp only [Pi.add_apply, chartPushedRaw_apply_of_notMem _ _ hy, add_zero]
  map_smul' c u := by
    funext y
    by_cases hy : y ∈ chartTargetEuclid (I := I) α
    · simp only [RingHom.id_apply, Pi.smul_apply, chartPushedRaw_apply_of_mem _ _ hy]
    · simp only [RingHom.id_apply, Pi.smul_apply, chartPushedRaw_apply_of_notMem _ _ hy, smul_zero]

@[simp] lemma chartPushedRawLinear_apply (α : M) (u : M → ℝ) :
    chartPushedRawLinear I α u = chartPushedRaw I α u := rfl

theorem contDiffOn_chartPushedRaw [IsManifold I ∞ M]
    (α : M) {χ : M → ℝ}
    (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source) :
    ContDiffOn ℝ ∞ (chartPushedRaw I α χ)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have h : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (extChartAt I α).source := by
    rw [extChartAt_source]
    exact hχs
  have hcomp := h.comp (contMDiffOn_extChartAt_symm (I := I) α)
    (fun _ hy => (extChartAt I α).map_target hy)
  have hm : MapsTo (toEuclidean (E := E)).symm (chartTargetEuclid (I := I) α)
      (extChartAt I α).target := by
    rw [chartTargetEuclid_eq_preimage_symm]
    exact mapsTo_preimage _ _
  exact (hcomp.contDiffOn.comp (toEuclidean (E := E)).symm.contDiff.contDiffOn hm).congr
    fun _ hy => chartPushedRaw_apply_of_mem α χ hy

variable [CompactSpace M]

lemma hasCompactSupport_chartPushedRaw
    {α : M} {u : M → ℝ} (hu_support : tsupport u ⊆ (chartAt H α).source) :
    HasCompactSupport (chartPushedRaw (I := I) (M := M) α u) := by
  exact (image_toEuclidean_extChartAt_tsupport_compact (I := I) hu_support).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_chartPushedRaw_subset_image (I := I) hu_support)

lemma tsupport_chartPushedRaw_subset_target
    {α : M} {u : M → ℝ} (hu_support : tsupport u ⊆ (chartAt H α).source) :
    tsupport (chartPushedRaw (I := I) (M := M) α u) ⊆
      chartTargetEuclid (I := I) (M := M) α := by
  exact (tsupport_chartPushedRaw_subset_image (I := I) hu_support).trans
    (image_toEuclidean_extChartAt_tsupport_subset_chartTargetEuclid (I := I) hu_support)

variable [I.Boundaryless] [IsManifold I ∞ M]

lemma contDiff_chartPushedRaw
    {α : M} {u : M → ℝ}
    (hu_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hu_support : tsupport u ⊆ (chartAt H α).source) :
    ContDiff ℝ ∞ (chartPushedRaw (I := I) (M := M) α u) := by
  exact (contDiffOn_chartPushedRaw α hu_smooth.contMDiffOn).contDiff_of_tsupport_subset
    (chartTargetEuclid_isOpen (I := I) α) (tsupport_chartPushedRaw_subset_target hu_support)

end DifferentialGeometry.Analysis.Sobolev.Chart

end
