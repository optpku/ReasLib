/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.Localization
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Manifold.Measure.UniformChartComparison
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.AtlasNorm.Atlas
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Basic
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.Approximation
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Local compactness and the atlas norm

A compactly supported partition of unity localizes each scalar field in
an open chart neighborhood. The finite norm comparison and the Cauchy
criterion also apply to manifolds with boundary.
-/

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Chart

open DifferentialGeometry.Integral.Measure
  (chartAtlasPOU chartAtlasPOUFinset chartAtlasPOU_isSubordinate riemannianMeasure)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [IsManifold I ∞ M] in
lemma chartPushed_eq_chartPushedRaw_pou_mul_on_target
    (ρ : SmoothPartitionOfUnity M I M Set.univ) (α : M) (u : M → ℝ)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartPushed (I := I) (M := M) ρ α u y =
      chartPushedRaw (I := I) (M := M) α
        (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) y := by
  classical
  unfold chartPushed
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α
    (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) hy]

omit [IsManifold I ∞ M] in
lemma chartPushedRaw_pou_mul_eq_zero_off_target
    (ρ : SmoothPartitionOfUnity M I M Set.univ) (α : M) (u : M → ℝ)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∉ chartTargetEuclid (I := I) (M := M) α) :
    chartPushedRaw (I := I) (M := M) α
      (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) y = 0 :=
  chartPushedRaw_apply_of_notMem (I := I) (M := M) α
    (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) hy

omit [IsManifold I ∞ M] in
lemma chartPushed_eq_chartPushedRaw_pou_ae
    (ρ : SmoothPartitionOfUnity M I M Set.univ) (α : M) (u : M → ℝ) :
    chartPushed (I := I) (M := M) ρ α u
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      chartPushedRaw (I := I) (M := M) α
        (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) := by
  filter_upwards [self_mem_ae_restrict
    (chartTargetEuclid_measurableSet (I := I) (M := M) α)] with y hy
  exact chartPushed_eq_chartPushedRaw_pou_mul_on_target
    (I := I) (M := M) ρ α u hy

variable [T2Space M] [CompactSpace M] [I.Boundaryless]

omit [I.Boundaryless] in
private lemma extChartAt_image_tsupport_pou_compact
    (α : M) :
    IsCompact ((extChartAt I α) ''
      (tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
        : M → ℝ))) ∧
    (extChartAt I α) ''
      (tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
        : M → ℝ)) ⊆
      (extChartAt I α).target := by
  have hsubord :
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M).IsSubordinate
        (fun α : M => (chartAt H α).source) :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate (I := I) (M := M)
  have hsupp_sub : tsupport
      ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆
      (chartAt H α).source := hsubord α
  exact image_extChartAt_tsupport_compact_subset_target
    (I := I) (M := M)
    (u := ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))
    (α := α) hsupp_sub

omit [I.Boundaryless] in
private lemma toEuclidean_image_tsupport_pou_compact_subset_target
    (α : M) :
    IsCompact (toEuclidean ''
        ((extChartAt I α) ''
          (tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ)))) ∧
      toEuclidean ''
        ((extChartAt I α) ''
          (tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ))) ⊆
        chartTargetEuclid (I := I) (M := M) α := by
  obtain ⟨hcomp, hsub⟩ :=
    extChartAt_image_tsupport_pou_compact (I := I) (M := M) α
  refine ⟨hcomp.image (toEuclidean (E := E)).continuous, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  exact ⟨z, hsub hz, rfl⟩

noncomputable def chartCompact (α : M) :
    Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  toEuclidean ''
    ((extChartAt I α) ''
      (tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ)))

omit [I.Boundaryless] in
private lemma chartCompact_isCompact (α : M) :
    IsCompact (chartCompact (I := I) (M := M) α) :=
  (toEuclidean_image_tsupport_pou_compact_subset_target (I := I) (M := M) α).1

omit [I.Boundaryless] in
private lemma chartCompact_subset_chartTargetEuclid (α : M) :
    chartCompact (I := I) (M := M) α ⊆ chartTargetEuclid (I := I) (M := M) α :=
  (toEuclidean_image_tsupport_pou_compact_subset_target (I := I) (M := M) α).2

private noncomputable def chartThickeningRadius (α : M) : ℝ :=
  ((chartCompact_isCompact (I := I) (M := M) α).exists_thickening_subset_open
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (chartCompact_subset_chartTargetEuclid (I := I) (M := M) α)).choose

private lemma chartThickeningRadius_pos (α : M) :
    0 < chartThickeningRadius (I := I) (M := M) α :=
  ((chartCompact_isCompact (I := I) (M := M) α).exists_thickening_subset_open
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (chartCompact_subset_chartTargetEuclid (I := I) (M := M) α)).choose_spec.1

private lemma chartThickeningRadius_subset (α : M) :
    Metric.thickening (chartThickeningRadius (I := I) (M := M) α)
        (chartCompact (I := I) (M := M) α) ⊆
      chartTargetEuclid (I := I) (M := M) α :=
  ((chartCompact_isCompact (I := I) (M := M) α).exists_thickening_subset_open
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (chartCompact_subset_chartTargetEuclid (I := I) (M := M) α)).choose_spec.2

noncomputable def chartNeighborhood (α : M) :
    Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  Metric.thickening (chartThickeningRadius (I := I) (M := M) α)
    (chartCompact (I := I) (M := M) α)

lemma chartNeighborhood_isOpen (α : M) :
    IsOpen (chartNeighborhood (I := I) (M := M) α) :=
  Metric.isOpen_thickening

lemma chartNeighborhood_isBounded (α : M) :
    Bornology.IsBounded (chartNeighborhood (I := I) (M := M) α) :=
  (chartCompact_isCompact (I := I) (M := M) α).isBounded.thickening

lemma chartNeighborhood_subset_chartTargetEuclid (α : M) :
    chartNeighborhood (I := I) (M := M) α ⊆ chartTargetEuclid (I := I) (M := M) α :=
  chartThickeningRadius_subset (I := I) (M := M) α

private lemma chartCompact_subset_chartNeighborhood (α : M) :
    chartCompact (I := I) (M := M) α ⊆ chartNeighborhood (I := I) (M := M) α :=
  Metric.self_subset_thickening
    (chartThickeningRadius_pos (I := I) (M := M) α)
    (chartCompact (I := I) (M := M) α)

omit [I.Boundaryless] in
lemma chartPushedRaw_pou_mul_eq_zero_off_chartCompact
    (α : M) (u : M → ℝ)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∉ chartCompact (I := I) (M := M) α) :
    chartPushedRaw (I := I) (M := M) α
      (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x) y = 0 := by
  classical
  by_cases hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α
  · apply chartPushedRaw_eq_zero_off_image_tsupport (I := I) (M := M) _ hy_target
    rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact hy ⟨_, ⟨x, tsupport_mul_subset_left hx, rfl⟩, rfl⟩
  · exact chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy_target

omit [I.Boundaryless] in
lemma chartPushedRaw_pou_mul_tsupport_subset_chartCompact (α : M) (u : M → ℝ) :
    tsupport (chartPushedRaw I α (fun x => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * u x)) ⊆
      chartCompact (I := I) α := by
  refine (chartCompact_isCompact (I := I) α).isClosed.closure_subset_iff.mpr ?_
  intro y hy
  exact by_contra fun h => hy (chartPushedRaw_pou_mul_eq_zero_off_chartCompact (I := I) α u h)

lemma chartPushedRaw_pou_mul_tsupport_subset_chartNeighborhood
    (α : M) (u : M → ℝ) :
    tsupport (chartPushedRaw (I := I) (M := M) α
      (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x)) ⊆
      chartNeighborhood (I := I) (M := M) α := by
  exact (chartPushedRaw_pou_mul_tsupport_subset_chartCompact (I := I) α u).trans
    (chartCompact_subset_chartNeighborhood (I := I) α)

omit [I.Boundaryless] in
lemma chartPushedRaw_pou_mul_hasCompactSupport
    (α : M) (u : M → ℝ) :
    HasCompactSupport (chartPushedRaw (I := I) (M := M) α
      (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x)) := by
  exact (chartCompact_isCompact (I := I) α).of_isClosed_subset
    (isClosed_tsupport _) (chartPushedRaw_pou_mul_tsupport_subset_chartCompact (I := I) α u)

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
omit [IsManifold I ∞ M] in
lemma chartPushedRaw_sub
    (α : M) (u v : M → ℝ) :
    chartPushedRaw (I := I) (M := M) α (fun x => u x - v x) =
      fun y => chartPushedRaw (I := I) (M := M) α u y -
        chartPushedRaw (I := I) (M := M) α v y := by
  classical
  funext y
  unfold chartPushedRaw
  by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
  · simp [hy]
  · simp [hy]

omit [I.Boundaryless] [CompactSpace M] in
omit [IsManifold I ∞ M] [T2Space M] in
lemma chartPushedRaw_pullbackToM_apply
    (α : M)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartPushedRaw (I := I) (M := M) α
        (pullbackToM (M := M) I α w) y =
      (chartTargetEuclid (I := I) (M := M) α).indicator w y := by
  classical
  by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
    rw [Set.indicator_of_mem hy]
    rw [pullbackToM_apply_of_mem (M := M) (I := I) α w
      (symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy)]
    obtain ⟨z, hz_target, hzy⟩ := hy
    have hz_eq : (extChartAt I α) ((extChartAt I α).symm z) = z :=
      (extChartAt I α).right_inv hz_target
    have hy_symm : (toEuclidean (E := E)).symm y = z := by
      rw [← hzy]; exact (toEuclidean (E := E)).symm_apply_apply z
    rw [hy_symm, hz_eq, ← hzy]
  · rw [chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy]
    rw [Set.indicator_of_notMem hy]

omit [I.Boundaryless] [CompactSpace M] in
omit [IsManifold I ∞ M] [T2Space M] in
lemma chartPushedRaw_pullbackToM_eq_indicator
    (α : M)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :
    chartPushedRaw (I := I) (M := M) α (pullbackToM (M := M) I α w) =
      (chartTargetEuclid (I := I) (M := M) α).indicator w := by
  funext y
  exact chartPushedRaw_pullbackToM_apply (I := I) (M := M) α w y

omit [I.Boundaryless] in
lemma pullbackToM_tsupport_subset_of_support_in_chartCompact
    (α : M)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
    (hw_support : tsupport w ⊆ chartCompact (I := I) (M := M) α) :
    tsupport (pullbackToM (M := M) I α w) ⊆ (chartAt H α).source := by
  classical
  set P : Set M :=
    (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
      (extChartAt I α).symm ((toEuclidean : E ≃L[ℝ] _).symm y)) ''
        chartCompact (I := I) (M := M) α
  have hP_compact : IsCompact P := by
    apply (chartCompact_isCompact (I := I) (M := M) α).image_of_continuousOn
    have hcompact_sub_target := chartCompact_subset_chartTargetEuclid (I := I) (M := M) α
    exact (continuousOn_symm_toEuclideanSymm (I := I) (M := M) α).mono hcompact_sub_target
  have hP_subset_source : P ⊆ (chartAt H α).source := by
    rintro x ⟨y, hy_compact, rfl⟩
    have hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α :=
      chartCompact_subset_chartTargetEuclid (I := I) (M := M) α hy_compact
    exact symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy_target
  have h_support_sub : Function.support (pullbackToM (M := M) I α w) ⊆ P := by
    intro x hx
    by_cases hxsource : x ∈ (chartAt H α).source
    · have hpb : pullbackToM (M := M) I α w x =
          w (toEuclidean (extChartAt I α x)) :=
        pullbackToM_apply_of_mem (M := M) (I := I) α w hxsource
      have hwy_ne : w (toEuclidean (extChartAt I α x)) ≠ 0 := by
        intro h
        apply hx
        rw [hpb, h]
      have hy_chartCompact :
          (toEuclidean : E ≃L[ℝ] _) (extChartAt I α x) ∈
            chartCompact (I := I) (M := M) α := by
        apply hw_support
        exact subset_tsupport _ (Function.mem_support.mpr hwy_ne)
      refine ⟨(toEuclidean : E ≃L[ℝ] _) (extChartAt I α x), hy_chartCompact, ?_⟩
      change (extChartAt I α).symm
        ((toEuclidean : E ≃L[ℝ] _).symm
          ((toEuclidean : E ≃L[ℝ] _) (extChartAt I α x))) = x
      have h_t_inv : (toEuclidean : E ≃L[ℝ] _).symm
          ((toEuclidean : E ≃L[ℝ] _) (extChartAt I α x)) = extChartAt I α x := by
        simp
      rw [h_t_inv]
      have hsource :
          x ∈ (extChartAt I α).source := by
        rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
          (I := I) (M := M)]
        exact hxsource
      exact (extChartAt I α).left_inv hsource
    · exfalso
      apply hx
      exact pullbackToM_apply_of_notMem (M := M) (I := I) α w hxsource
  have h_P_closed : IsClosed P := hP_compact.isClosed
  have h_tsupp_sub_P : tsupport (pullbackToM (M := M) I α w) ⊆ P := by
    rw [tsupport]
    exact h_P_closed.closure_subset_iff.mpr h_support_sub
  exact h_tsupp_sub_P.trans hP_subset_source

lemma memW1p_chartPushedRaw_pou_mul_of_memWkpChart
    {p : ℝ≥0∞}
    {u : M → ℝ}
    (hu : MemWkpChart (I := I) (M := M) 1 p u)
    (α : M) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) p
      (chartPushedRaw (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  exact (Euclidean.MemW1p_congr_ae (chartTargetEuclid_isOpen (I := I) α)
    (chartPushed_eq_chartPushedRaw_pou_ae (chartAtlasPOU I M) α u)).mp
      (Euclidean.MemWkp.one_iff_memW1p.mp (hu α))

lemma memW1p_chartPushedRaw_pou_mul_chartNeighborhood
    {p : ℝ≥0∞}
    {u : M → ℝ}
    (hu : MemWkpChart (I := I) (M := M) 1 p u)
    (α : M) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) p
      (chartPushedRaw (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x))
      (chartNeighborhood (I := I) (M := M) α) := by
  classical
  exact ((memW1p_chartPushedRaw_pou_mul_of_memWkpChart hu α).someWitness.restrict
    (chartNeighborhood_isOpen (I := I) α) (chartNeighborhood_subset_chartTargetEuclid (I := I) α)).memW1p

lemma memW01p_chartPushedRaw_pou_mul_chartNeighborhood
    [NeZero (Module.finrank ℝ E)]
    {p : ℝ} (hp_one : 1 < p)
    {u : M → ℝ}
    (hu : MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p) u)
    (α : M) :
    DeGiorgi.MemW01p (d := Module.finrank ℝ E) (ENNReal.ofReal p)
      (chartPushedRaw (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x))
      (chartNeighborhood (I := I) (M := M) α) := by
  classical
  have h_w1p := memW1p_chartPushedRaw_pou_mul_chartNeighborhood (I := I) (M := M) hu α
  have h_support := chartPushedRaw_pou_mul_tsupport_subset_chartNeighborhood (I := I) (M := M) α u
  have h_compact := chartPushedRaw_pou_mul_hasCompactSupport (I := I) (M := M) α u
  exact DeGiorgi.memW01p_of_memW1p_of_tsupport_subset
    (chartNeighborhood_isOpen (I := I) (M := M) α) hp_one h_w1p h_compact h_support

/-- Restricting a localized field to the bounded neighborhood of its support
does not increase any of its chart Sobolev norms. -/
theorem wkpNorm_chartPushedRaw_pou_mul_chartNeighborhood_le {k : ℕ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : M → ℝ} (hu : MemWkpChart (I := I) k p u) (α : M) :
    Euclidean.iteratedWeakSobolevNorm k p
      (chartPushedRaw I α (fun x => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * u x))
      (chartNeighborhood (I := I) α) ≤ wkpNormChart (I := I) k p u := by
  have hopen := chartNeighborhood_isOpen (I := I) α
  have hsub := chartNeighborhood_subset_chartTargetEuclid (I := I) α
  have hae := chartPushed_eq_chartPushedRaw_pou_ae (chartAtlasPOU I M) α u
  rw [← Euclidean.wkpNorm_congr_ae hp hopen
    (hae.filter_mono (ae_mono (Measure.restrict_mono_set _ hsub)))]
  exact (Euclidean.wkpNorm_mono_set hp hopen hsub (hu α)).trans (ENNReal.le_tsum (f := fun β =>
    Euclidean.iteratedWeakSobolevNorm k p (chartPushed (chartAtlasPOU I M) β u)
      (chartTargetEuclid (I := I) β)) α)

omit [I.Boundaryless] in
lemma pullbackToM_chartCompact_indicator_tsupport_subset_chart_source
    (α : M)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :
    tsupport (pullbackToM (M := M) I α
        ((chartCompact (I := I) (M := M) α).indicator w)) ⊆
      (chartAt H α).source := by
  classical
  have h_support_indic : Function.support
      ((chartCompact (I := I) (M := M) α).indicator w) ⊆
      chartCompact (I := I) (M := M) α := by
    intro y hy
    by_contra hcontra
    apply hy
    exact Set.indicator_of_notMem hcontra _
  have h_chartCompact_closed : IsClosed (chartCompact (I := I) (M := M) α) :=
    (chartCompact_isCompact (I := I) (M := M) α).isClosed
  have h_tsupp_indic : tsupport
      ((chartCompact (I := I) (M := M) α).indicator w) ⊆
      chartCompact (I := I) (M := M) α := by
    rw [tsupport]
    exact h_chartCompact_closed.closure_subset_iff.mpr h_support_indic
  exact pullbackToM_tsupport_subset_of_support_in_chartCompact
    (I := I) (M := M) α _ h_tsupp_indic

omit [I.Boundaryless] in
lemma pullbackToM_chartCompact_indicator_hasCompactSupport
    (α : M)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :
    HasCompactSupport (pullbackToM (M := M) I α
        ((chartCompact (I := I) (M := M) α).indicator w)) := by
  exact HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
lemma chartPushedRaw_pullbackToM_chartCompact_indicator
    (α : M)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :
    chartPushedRaw (I := I) (M := M) α
      (pullbackToM (M := M) I α
        ((chartCompact (I := I) (M := M) α).indicator w)) =
      (chartCompact (I := I) (M := M) α).indicator w := by
  classical
  funext y
  rw [chartPushedRaw_pullbackToM_apply (I := I) (M := M) α _ y]
  by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]
    rw [Set.indicator_of_notMem]
    intro hy_compact
    exact hy (chartCompact_subset_chartTargetEuclid (I := I) (M := M) α hy_compact)

omit [I.Boundaryless] in
/-- One finite sum bounds the global norm of any measurable scalar field.
The constants depend on the atlas, exponent and metric only. -/
theorem eLpNorm_riemannianMeasure_le_sum_chartPushedRaw
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    ∃ C : M → ℝ, (∀ α, 0 < C α) ∧ ∀ {u : M → ℝ}, Measurable u →
      eLpNorm u p (riemannianMeasure g (chartAtlasPOU I M)) ≤
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), ENNReal.ofReal (C α) *
          eLpNorm (chartPushedRaw I α (fun x => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * u x))
            p (volume.restrict (chartTargetEuclid (I := I) α)) := by
  classical
  let ρ (α : M) : M → ℝ := (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
  choose C hC hbound using fun α => eLpNorm_riemannianMeasure_le_const_mul_eLpNorm_chartPushedRaw_uniform_of_subset
    g α (K := tsupport (ρ α)) (isClosed_tsupport _).isCompact
      (chartAtlasPOU_isSubordinate I M α) hp hp_top
  refine ⟨C, hC, fun {u} hu => ?_⟩
  have hid : u = ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), fun x => ρ α x * u x := by
    ext x
    rw [Finset.sum_apply, ← Finset.sum_mul, show ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), ρ α x = 1 from
      chartAtlasPOU_finset_sum_eq_one (I := I) x, one_mul]
  conv_lhs => rw [hid]
  refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun α _ => ?_)
  exact hbound α (((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff.continuous.measurable).mul hu)
    tsupport_mul_subset_left

omit [I.Boundaryless] in
/-- Chart membership controls the global norm with the Riemannian measure. -/
theorem memLp_riemannianMeasure_of_memWkpChart
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {k : ℕ}
    {u : M → ℝ} (hmeas : Measurable u) (hu : MemWkpChart (I := I) k p u) :
    MemLp u p (riemannianMeasure g (chartAtlasPOU I M)) := by
  obtain ⟨C, _, hbound⟩ := eLpNorm_riemannianMeasure_le_sum_chartPushedRaw g hp hp_top
  refine lt_of_le_of_lt (hbound hmeas) (ENNReal.sum_lt_top.mpr fun α _ => ?_)
  rw [← eLpNorm_congr_ae (chartPushed_eq_chartPushedRaw_pou_ae (chartAtlasPOU I M) α u)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu α).memLp.eLpNorm_lt_top

omit [I.Boundaryless] in
/-- A Cauchy sequence of localized functions in each chart determines a
global limit. The argument works for charts with and without boundary. -/
theorem exists_tendstoInLp_of_chartPushedRaw_cauchy
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {u : ℕ → M → ℝ} (hu : ∀ n, Measurable (u n))
    (hm : ∀ n, MemLp (u n) p (riemannianMeasure g (chartAtlasPOU I M)))
    (hc : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      Tendsto (fun jk : ℕ × ℕ => eLpNorm (chartPushedRaw I α
        (fun x => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * (u jk.1 x - u jk.2 x)))
        p (volume.restrict (chartTargetEuclid (I := I) α))) atTop (𝓝 0)) :
    ∃ v, TendstoInLp p (riemannianMeasure g (chartAtlasPOU I M)) u v := by
  classical
  obtain ⟨C, _, hbound⟩ := eLpNorm_riemannianMeasure_le_sum_chartPushedRaw g hp.out hp_top
  apply exists_tendstoInLp_of_cauchy_eLpNorm hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    (fun jk => hbound ((hu jk.1).sub (hu jk.2)))
  simpa only [mul_zero, Finset.sum_const_zero, Pi.sub_apply] using!
    tendsto_finsetSum (chartAtlasPOUFinset (I := I) (M := M)) fun α hα =>
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (C α)) (hc α hα)
        (Or.inr ENNReal.ofReal_ne_top)

end DifferentialGeometry.Analysis.Sobolev.Chart
