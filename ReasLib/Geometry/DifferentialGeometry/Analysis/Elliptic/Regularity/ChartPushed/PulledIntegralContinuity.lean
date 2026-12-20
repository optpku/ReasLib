/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.Weighted
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication.LeibnizSource
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Variational.SmoothApproximation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Variational.ArbitraryTest
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Operator.ChartMeasureEquiv
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartPulledIntegralContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalLimit
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalLimitGeneral
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1ComplFromDom
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M]

section

variable [SigmaCompactSpace M]

private def chartSourcePreimage (α : M) (θ : EuclN → ℝ) : Set M :=
  (fun y : EuclN => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)) ''
    (tsupport θ)

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartSourcePreimage_isCompact
    (α : M) {θ : EuclN → ℝ} (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    IsCompact (chartSourcePreimage (I := I) (M := M) α θ) := by
  classical
  unfold chartSourcePreimage
  exact (hθ_cs : IsCompact (tsupport θ)).image_of_continuousOn
    ((continuousOn_symm_toEuclideanSymm (I := I) (M := M) α).mono hθ_support)

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartSourcePreimage_subset_chartSource
    (α : M) {θ : EuclN → ℝ}
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    chartSourcePreimage (I := I) (M := M) α θ ⊆ (chartAt H α).source := by
  classical
  unfold chartSourcePreimage
  intro x hx
  rcases hx with ⟨y, hy_support, hxy⟩
  rw [← hxy]
  exact symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α (hθ_support hy_support)

noncomputable def chartPulledIntegralWeight
    (g : SmoothRiemannianMetric I M) (α : M) (θ : EuclN → ℝ) : M → ℝ := by
  classical
  exact fun x : M =>
    if hx : x ∈ (chartAt H α).source then
      θ ((toEuclidean (E := E)) ((extChartAt I α) x)) / chartDensity g α x
    else 0

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma chartPulledIntegralWeight_apply_of_mem
    (g : SmoothRiemannianMetric I M) (α : M) (θ : EuclN → ℝ) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    chartPulledIntegralWeight (I := I) (M := M) g α θ x =
      θ ((toEuclidean (E := E)) ((extChartAt I α) x)) / chartDensity g α x := by
  classical
  unfold chartPulledIntegralWeight
  exact dite_eq_left hx

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartPulledIntegralWeight_apply_of_notMem
    (g : SmoothRiemannianMetric I M) (α : M) (θ : EuclN → ℝ) {x : M}
    (hx : x ∉ (chartAt H α).source) :
    chartPulledIntegralWeight (I := I) (M := M) g α θ x = 0 := by
  classical
  unfold chartPulledIntegralWeight
  exact dite_eq_right hx

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartPulledIntegralWeight_support_subset
    (g : SmoothRiemannianMetric I M) (α : M) (θ : EuclN → ℝ) :
    Function.support (chartPulledIntegralWeight (I := I) (M := M) g α θ) ⊆
      chartSourcePreimage (I := I) (M := M) α θ := by
  intro x hx
  by_cases hs : x ∈ (chartAt H α).source
  · refine ⟨toEuclidean (extChartAt I α x), subset_tsupport _ ?_, ?_⟩
    · intro hz
      apply hx
      rw [chartPulledIntegralWeight_apply_of_mem g α θ hs, hz, zero_div]
    · dsimp only
      rw [ContinuousLinearEquiv.symm_apply_apply, (extChartAt I α).left_inv (by
        rwa [extChartAt_source_eq_chartAt_source])]
  · exact (hx (chartPulledIntegralWeight_apply_of_notMem g α θ hs)).elim

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma chartPulledIntegralWeight_tsupport_subset
    (g : SmoothRiemannianMetric I M) (α : M) {θ : EuclN → ℝ}
    (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    tsupport (chartPulledIntegralWeight (I := I) (M := M) g α θ) ⊆
      chartSourcePreimage (I := I) (M := M) α θ := by
  classical
  refine closure_minimal
    (chartPulledIntegralWeight_support_subset (I := I) (M := M) g α θ) ?_
  exact (chartSourcePreimage_isCompact (I := I) (M := M) α hθ_cs hθ_support).isClosed

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma chartPulledIntegralWeight_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (α : M) {θ : EuclN → ℝ}
    (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    HasCompactSupport (chartPulledIntegralWeight (I := I) (M := M) g α θ) :=
  HasCompactSupport.of_support_subset_isCompact
    (chartSourcePreimage_isCompact (I := I) (M := M) α hθ_cs hθ_support)
    (chartPulledIntegralWeight_support_subset (I := I) (M := M) g α θ)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma chartPulledIntegralWeight_tsupport_subset_chartSource
    (g : SmoothRiemannianMetric I M) (α : M) {θ : EuclN → ℝ}
    (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    tsupport (chartPulledIntegralWeight (I := I) (M := M) g α θ) ⊆
      (chartAt H α).source :=
  (chartPulledIntegralWeight_tsupport_subset (I := I) (M := M) g α
      hθ_cs hθ_support).trans
    (chartSourcePreimage_subset_chartSource (I := I) (M := M) α hθ_support)

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chart_map_continuousOn (α : M) :
    ContinuousOn (fun x : M => (toEuclidean (E := E)) ((extChartAt I α) x))
      (chartAt H α).source := by
  have h_ext : ContinuousOn (extChartAt I α) (chartAt H α).source := by
    have h_source : (chartAt H α).source = (extChartAt I α).source :=
      (DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
        (I := I) (M := M) α).symm
    rw [h_source]; exact continuousOn_extChartAt α
  exact (toEuclidean (E := E)).continuous.continuousOn.comp h_ext (Set.mapsTo_univ _ _)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartPulledIntegralWeight_continuousOn_chartSource
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) :
    ContinuousOn (chartPulledIntegralWeight (I := I) (M := M) g α θ)
      (chartAt H α).source := by
  refine ContinuousOn.congr ?_ (fun _ hx => chartPulledIntegralWeight_apply_of_mem g α θ hx)
  exact (hθ_cont.comp_continuousOn (chart_map_continuousOn (I := I) α)).div
    (chartDensity_continuousOn g α) fun _ hx => (chartDensity_pos g α hx).ne'

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
lemma chartPulledIntegralWeight_continuous
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    Continuous (chartPulledIntegralWeight (I := I) (M := M) g α θ) := by
  refine continuous_of_tsupport fun x hx => ?_
  exact (chartPulledIntegralWeight_continuousOn_chartSource g α hθ_cont).continuousAt
    ((chartAt H α).open_source.mem_nhds
      (chartPulledIntegralWeight_tsupport_subset_chartSource g α hθ_cs hθ_support hx))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma chartPulledIntegralWeight_memLp
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp (chartPulledIntegralWeight (I := I) (M := M) g α θ) 2
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  exact (chartPulledIntegralWeight_continuous (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support).memLp_of_hasCompactSupport
    (chartPulledIntegralWeight_hasCompactSupport g α hθ_cs hθ_support)

noncomputable def chartPulledIntegralWeightLp
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (chartPulledIntegralWeight_memLp (I := I) (M := M) g α
    hθ_cont hθ_cs hθ_support).toLp _

noncomputable def chartPulledIntegralCLM
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ] ℝ :=
  (innerSL ℝ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ] ℝ)
    (chartPulledIntegralWeightLp (I := I) (M := M) g α hθ_cont hθ_cs hθ_support)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPulledIntegralCLM_norm_le
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ‖chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support‖ ≤ C := by
  refine ⟨‖chartPulledIntegralWeightLp (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support‖, norm_nonneg _, ?_⟩
  unfold chartPulledIntegralCLM
  exact le_of_eq (innerSL_apply_norm (𝕜 := ℝ)
    (chartPulledIntegralWeightLp (I := I) (M := M) g α hθ_cont hθ_cs hθ_support))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Evaluate the coordinate functional directly on any representative of an L²
class. The reciprocal density in the weight cancels the volume density. -/
theorem chartPulledIntegralCLM_apply_of_ae_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) α)
    (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) {v : M → ℝ}
    (hv : F =ᵐ[riemannianVolumeMeasure I M g] v) :
    chartPulledIntegralCLM g α hθ_cont hθ_cs hθ_support F =
      ∫ y in chartTargetEuclid (I := I) α, v (chartInverseEuclidean (I := I) α y) * θ y := by
  let w := chartPulledIntegralWeight g α θ
  have hw : chartPulledIntegralWeightLp g α hθ_cont hθ_cs hθ_support =ᵐ[
      riemannianVolumeMeasure I M g] w :=
    MemLp.coeFn_toLp (chartPulledIntegralWeight_memLp g α hθ_cont hθ_cs hθ_support)
  have hm : AEStronglyMeasurable (fun x => v x * w x) (riemannianVolumeMeasure I M g) :=
    (((Lp.stronglyMeasurable F).aestronglyMeasurable).congr hv).mul
      (chartPulledIntegralWeight_continuous g α hθ_cont hθ_cs hθ_support).aestronglyMeasurable
  have hs : ∀ x, x ∉ (chartAt H α).source → v x * w x = 0 := by
    intro x hx
    exact mul_eq_zero_of_right _ (chartPulledIntegralWeight_apply_of_notMem g α θ hx)
  unfold chartPulledIntegralCLM
  rw [innerSL_apply_apply, L2.inner_def]
  calc
    _ = ∫ x, v x * w x ∂riemannianVolumeMeasure I M g := by
      refine integral_congr_ae ?_
      filter_upwards [hv, hw] with x h₁ h₂
      rw [h₁, h₂]
      exact RCLike.inner_apply _ _
    _ = _ := by
      rw [integral_riemannianVolumeMeasure_eq_euclideanChartMeasure_of_support g α hm hs,
        integral_euclideanChartMeasure]
      refine setIntegral_congr_fun
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_measurableSet
          (I := I) α) fun y hy => ?_
      have hx := mapsTo_chartInverseEuclidean (I := I) α hy
      have ht := mapsTo_toEuclidean_symm_chartTargetEuclid (I := I) α hy
      have hpos := chartDensityOnEuclidean_pos g α hy
      have hw' : w (chartInverseEuclidean (I := I) α y) =
          θ y / chartDensityOnEuclidean g α y := by
        dsimp only [w]
        rw [chartPulledIntegralWeight_apply_of_mem g α θ hx]
        unfold chartDensityOnEuclidean chartInverseEuclidean
        rw [(extChartAt I α).right_inv ht, ContinuousLinearEquiv.apply_symm_apply]
      rw [smul_eq_mul, hw', mul_left_comm, mul_div_cancel₀ _ hpos.ne']

end

variable [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPulledIntegralCLM_smoothToLp
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (v : SmoothScalar g) :
    chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support
        (smoothToLp (I := I) (M := M) g v) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        v.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          θ y ∂(volume : Measure EuclN) := by
  exact chartPulledIntegralCLM_apply_of_ae_eq g α hθ_cont hθ_cs hθ_support _
    (MemLp.coeFn_toLp v.memLp_two)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPulledIntegralCLM_continuous
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    Continuous (chartPulledIntegralCLM (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support) :=
  (chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support).continuous

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPulledIntegralCLM_tendsto
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {F : ℕ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    {F_lim : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (h_tendsto : Tendsto F atTop (𝓝 F_lim)) :
    Tendsto (fun n => chartPulledIntegralCLM (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support (F n)) atTop
      (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
        hθ_cont hθ_cs hθ_support F_lim)) :=
  ((chartPulledIntegralCLM_continuous (I := I) (M := M) g α
    hθ_cont hθ_cs hθ_support).tendsto _).comp h_tendsto

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPulledIntegralCLM_tendsto_of_smoothToLp_tendsto
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {v : ℕ → SmoothScalar g}
    {F_lim : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (h_tendsto : Tendsto (fun n => smoothToLp (I := I) (M := M) g (v n))
      atTop (𝓝 F_lim)) :
    Tendsto (fun n => ∫ y in chartTargetEuclid (I := I) (M := M) α,
        (v n).toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          θ y ∂(volume : Measure EuclN)) atTop
      (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
        hθ_cont hθ_cs hθ_support F_lim)) := by
  have h_smooth_formula : (fun n => ∫ y in chartTargetEuclid (I := I) (M := M) α,
        (v n).toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          θ y ∂(volume : Measure EuclN)) =
      (fun n => chartPulledIntegralCLM (I := I) (M := M) g α
          hθ_cont hθ_cs hθ_support (smoothToLp (I := I) (M := M) g (v n))) := by
    funext n
    exact (chartPulledIntegralCLM_smoothToLp (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support (v n)).symm
  rw [h_smooth_formula]
  exact chartPulledIntegralCLM_tendsto (I := I) (M := M) g α
    hθ_cont hθ_cs hθ_support h_tendsto

omit [NeZero (Module.finrank ℝ E)] in
lemma smoothToLp_pouScalar_oneSubLap_eq_fHLeibniz
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    smoothToLp (I := I) (M := M) g
        (pouScalar (I := I) (M := M) α v).oneSubLapClassical =
      leibnizCompensatedSource (I := I) (M := M) g α
        (smoothToH1Compl (I := I) (M := M) g v)
        (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v) := by
  classical
  apply MeasureTheory.Lp.ext
  have h_lhs_aeeq : (smoothToLp (I := I) (M := M) g
      (pouScalar (I := I) (M := M) α v).oneSubLapClassical : Lp ℝ 2 _) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (pouScalar (I := I) (M := M) α v).oneSubLapClassical.toFun :=
    MemLp.coeFn_toLp (pouScalar (I := I) (M := M) α v).oneSubLapClassical.memLp_two
  have h_rhs_aeeq : (pouScalar (I := I) (M := M) α v).oneSubLapClassical.toFun =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      ((leibnizCompensatedSource (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g v)
          (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v)
          : Lp ℝ 2 _) : M → ℝ) :=
    pouScalar_oneSubLap_aeEq_fHLeibniz_smooth (I := I) (M := M) g α v
  exact h_lhs_aeeq.trans h_rhs_aeeq

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPulledIntegralCLM_pouScalar_oneSubLap_eq_fHLeibniz_smooth
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (v : SmoothScalar g) :
    chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support
        (smoothToLp (I := I) (M := M) g
          (pouScalar (I := I) (M := M) α v).oneSubLapClassical) =
      chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support
        (leibnizCompensatedSource (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g v)
          (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v)) := by
  rw [smoothToLp_pouScalar_oneSubLap_eq_fHLeibniz (I := I) (M := M) g α v]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPulledIntegralCLM_RHS_tendsto_of_fHLeibniz_tendsto
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl g) (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {v : ℕ → SmoothScalar g}
    (h_fHLeibniz_tendsto :
      Tendsto (fun n => leibnizCompensatedSource (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g (v n))
          (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) (v n)))
        atTop (𝓝 (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h))) :
    Tendsto (fun n => chartPulledIntegralCLM (I := I) (M := M) g α
        hθ_cont hθ_cs hθ_support
        (smoothToLp (I := I) (M := M) g
          (pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical))
      atTop (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
        hθ_cont hθ_cs hθ_support
        (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h))) := by
  classical
  have h_eq_n : ∀ n,
      smoothToLp (I := I) (M := M) g
          (pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical =
      leibnizCompensatedSource (I := I) (M := M) g α
        (smoothToH1Compl (I := I) (M := M) g (v n))
        (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) (v n)) :=
    fun n => smoothToLp_pouScalar_oneSubLap_eq_fHLeibniz
      (I := I) (M := M) g α (v n)
  have h_funeq : (fun n => chartPulledIntegralCLM (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support
      (smoothToLp (I := I) (M := M) g
        (pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical)) =
    fun n => chartPulledIntegralCLM (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support
      (leibnizCompensatedSource (I := I) (M := M) g α
        (smoothToH1Compl (I := I) (M := M) g (v n))
        (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) (v n))) := by
    funext n
    rw [h_eq_n n]
  rw [h_funeq]
  exact chartPulledIntegralCLM_tendsto (I := I) (M := M) g α
    hθ_cont hθ_cs hθ_support h_fHLeibniz_tendsto

omit [NeZero (Module.finrank ℝ E)] in
theorem rhs_integral_smooth_tendsto_chartPulledIntegralCLM_fHLeibniz
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl g) (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {v : ℕ → SmoothScalar g}
    (h_fHLeibniz_tendsto :
      Tendsto (fun n => leibnizCompensatedSource (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g (v n))
          (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) (v n)))
        atTop (𝓝 (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h))) :
    Tendsto (fun n => ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          ψ y ∂(volume : Measure EuclN))
      atTop (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
        (θ := fun y => densityOnEuclid (I := I) g α y * ψ y)
        (by
          refine continuous_iff_continuousAt.mpr fun y => ?_
          by_cases hy : y ∈ tsupport ψ
          · have hy_T : y ∈ chartTargetEuclid (I := I) (M := M) α := hψ_support hy
            have hOpen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
              Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
            have h_dens : ContinuousAt (densityOnEuclid (I := I) g α) y :=
              ((densityOnEuclid_contDiffOn (I := I) g α).continuousOn).continuousAt
                (hOpen.mem_nhds hy_T)
            exact h_dens.mul hψ.continuous.continuousAt
          · have h_compl_open : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport _).isOpen_compl
            have h_ev : (fun y => densityOnEuclid (I := I) g α y * ψ y) =ᶠ[𝓝 y]
                (fun _ => (0 : ℝ)) := by
              filter_upwards [h_compl_open.mem_nhds hy] with z hz
              have hψ_z : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
              rw [hψ_z, mul_zero]
            refine ContinuousAt.congr ?_ h_ev.symm
            exact continuousAt_const)
        (by
          refine HasCompactSupport.intro (hψ_cs : IsCompact (tsupport ψ)) (fun y hy => ?_)
          have hψ_y : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
          rw [hψ_y, mul_zero])
        (by
          refine subset_trans (closure_mono ?_) hψ_support
          intro y hy
          rw [Function.mem_support] at hy
          by_contra hyψ
          apply hy
          have hψ_y : ψ y = 0 := Function.notMem_support.mp hyψ
          rw [hψ_y, mul_zero])
        (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h))) := by
  classical
  set θ : EuclN → ℝ := fun y : EuclN => densityOnEuclid (I := I) g α y * ψ y with hθ_def
  have hθ_cont : Continuous θ := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y ∈ tsupport ψ
    · have hy_T : y ∈ chartTargetEuclid (I := I) (M := M) α := hψ_support hy
      have hOpen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
        Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
      have h_dens : ContinuousAt (densityOnEuclid (I := I) g α) y :=
        ((densityOnEuclid_contDiffOn (I := I) g α).continuousOn).continuousAt
          (hOpen.mem_nhds hy_T)
      exact h_dens.mul hψ.continuous.continuousAt
    · have h_compl_open : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport _).isOpen_compl
      have h_ev : (fun y => densityOnEuclid (I := I) g α y * ψ y) =ᶠ[𝓝 y]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [h_compl_open.mem_nhds hy] with z hz
        have hψ_z : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
        rw [hψ_z, mul_zero]
      refine ContinuousAt.congr ?_ h_ev.symm
      exact continuousAt_const
  have hθ_cs : HasCompactSupport θ :=
    HasCompactSupport.intro (hψ_cs : IsCompact (tsupport ψ)) (fun y hy => by
      have hψ_y : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
      change densityOnEuclid (I := I) g α y * ψ y = 0
      rw [hψ_y, mul_zero])
  have hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α := by
    refine subset_trans (closure_mono ?_) hψ_support
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hyψ
    apply hy
    have hψ_y : ψ y = 0 := Function.notMem_support.mp hyψ
    change densityOnEuclid (I := I) g α y * ψ y = 0
    rw [hψ_y, mul_zero]
  have h_eq_smooth : ∀ n,
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
            ψ y ∂(volume : Measure EuclN) =
      chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support
        (smoothToLp (I := I) (M := M) g
          (pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical) := by
    intro n
    rw [chartPulledIntegralCLM_smoothToLp (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support
      (pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical]
    refine MeasureTheory.setIntegral_congr_fun
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
        (I := I) (M := M) α).measurableSet ?_
    intro y _hy
    change densityOnEuclid (I := I) g α y *
        ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
        ψ y =
      ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
        (densityOnEuclid (I := I) g α y * ψ y)
    ring
  rw [show (fun n => ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
            ψ y ∂(volume : Measure EuclN)) =
        (fun n => chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support
          (smoothToLp (I := I) (M := M) g
            (pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical)) from
      funext h_eq_smooth]
  exact chartPulledIntegralCLM_RHS_tendsto_of_fHLeibniz_tendsto
    (I := I) (M := M) g α u_h hu_h hθ_cont hθ_cs hθ_support h_fHLeibniz_tendsto

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacianDomain_variational_identity_partial
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl g) (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {v : ℕ → SmoothScalar g}
    (h_fHLeibniz_tendsto :
      Tendsto (fun n => leibnizCompensatedSource (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g (v n))
          (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) (v n)))
        atTop (𝓝 (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h))) :
    Tendsto (fun n => ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          ψ y ∂(volume : Measure EuclN))
      atTop (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
        (θ := fun y : EuclN => densityOnEuclid (I := I) g α y * ψ y)
        (by
          refine continuous_iff_continuousAt.mpr fun y => ?_
          by_cases hy : y ∈ tsupport ψ
          · have hy_T : y ∈ chartTargetEuclid (I := I) (M := M) α := hψ_support hy
            have hOpen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
              Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
            have h_dens : ContinuousAt (densityOnEuclid (I := I) g α) y :=
              ((densityOnEuclid_contDiffOn (I := I) g α).continuousOn).continuousAt
                (hOpen.mem_nhds hy_T)
            exact h_dens.mul hψ.continuous.continuousAt
          · have h_compl_open : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport _).isOpen_compl
            have h_ev : (fun y => densityOnEuclid (I := I) g α y * ψ y) =ᶠ[𝓝 y]
                (fun _ => (0 : ℝ)) := by
              filter_upwards [h_compl_open.mem_nhds hy] with z hz
              have hψ_z : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
              rw [hψ_z, mul_zero]
            refine ContinuousAt.congr ?_ h_ev.symm
            exact continuousAt_const)
        (by
          refine HasCompactSupport.intro (hψ_cs : IsCompact (tsupport ψ)) (fun y hy => ?_)
          have hψ_y : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
          rw [hψ_y, mul_zero])
        (by
          refine subset_trans (closure_mono ?_) hψ_support
          intro y hy
          rw [Function.mem_support] at hy
          by_contra hyψ
          apply hy
          have hψ_y : ψ y = 0 := Function.notMem_support.mp hyψ
          rw [hψ_y, mul_zero])
        (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h))) := by
  exact rhs_integral_smooth_tendsto_chartPulledIntegralCLM_fHLeibniz
    (I := I) (M := M) g α u_h hu_h hψ hψ_cs hψ_support h_fHLeibniz_tendsto

end ChartPulledIntegralContinuity
end Laplacian
end Analysis
end DifferentialGeometry

end
