/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.LpSeminorm.Power
import ReasLib.MeasureTheory.Integral.LIntegral
import ReasLib.Topology.Compactness.Positivity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.AbsoluteContinuity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.Localization
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Integral.Measure in
theorem volume_restrict_eq
    [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (α : M) :
    (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := I) (M := M) g).restrict (chartAt H α).source =
      (DifferentialGeometry.Integral.Measure.chartLocalMeasure
        (I := I) g α).restrict (chartAt H α).source := by
  rw [riemannianVolumeMeasure_restrict_chartSource g α,
    Measure.restrict_eq_self_of_ae_mem (ae_chartLocalMeasure_mem_source g α)]

open DifferentialGeometry.Integral.Measure in
theorem integral_eq_chartLocalMeasure_of_support_in_chart
    [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (α : M) {f : M → ℝ}
    (hsupp : ∀ x, x ∉ (chartAt H α).source → f x = 0) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, f x ∂(chartLocalMeasure (I := I) g α) := by
  exact integral_riemannianVolumeMeasure_eq_chartLocalMeasure_of_support g α hsupp

open DifferentialGeometry.Integral.Measure in
theorem integral_eq_integral_chartDensity_of_support_in_chart
    [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (α : M) {f : M → ℝ} (hf : Measurable f)
    (hsupp : ∀ x, x ∉ (chartAt H α).source → f x = 0) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y in (extChartAt I α).target,
        chartDensity g α ((extChartAt I α).symm y) * f ((extChartAt I α).symm y)
        ∂(modelHaar (E := E)) := by
  rw [integral_eq_chartLocalMeasure_of_support_in_chart g α hsupp,
    integral_chartLocalMeasure g α f hf]

open DifferentialGeometry.Integral.Measure in
theorem chart_int_eq_global
    [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (α : M) {f : M → ℝ}
    (hf : Integrable f
      (DifferentialGeometry.Integral.Measure.chartLocalMeasure (I := I) g α))
    (hsupp : ∀ x, x ∉ (chartAt H α).source → f x = 0) :
    Integrable f
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          (I := I) (M := M) g) ∧
      ∫ x, f x ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          (I := I) (M := M) g) =
        ∫ x, f x ∂(DifferentialGeometry.Integral.Measure.chartLocalMeasure
          (I := I) g α) := by
  exact ⟨(integrable_riemannianVolumeMeasure_iff_of_support g α hsupp).mpr hf,
    integral_eq_chartLocalMeasure_of_support_in_chart g α hsupp⟩

variable (I)

def chartPushedRaw (α : M) (u : M → ℝ) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := by
  classical
  exact fun y =>
    if y ∈ chartTargetEuclid (I := I) (M := M) α then
      u ((extChartAt I α).symm (toEuclidean.symm y))
    else 0

variable {I}

omit [IsManifold I ∞ M] in
@[simp]
lemma chartPushedRaw_apply_of_mem (α : M) (u : M → ℝ)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartPushedRaw I α u y =
      u ((extChartAt I α).symm (toEuclidean.symm y)) := by
  classical
  unfold chartPushedRaw; simp [hy]

omit [IsManifold I ∞ M] in
@[simp]
lemma chartPushedRaw_apply_of_notMem (α : M) (u : M → ℝ)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∉ chartTargetEuclid (I := I) (M := M) α) :
    chartPushedRaw I α u y = 0 := by
  classical
  unfold chartPushedRaw; simp [hy]

omit [IsManifold I ∞ M] in
/-- On the chart target, pushing a partition-weighted function agrees with the raw pushforward. -/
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
lemma chartPushedRaw_mul (α : M) (u v : M → ℝ) :
    chartPushedRaw I α (fun x => u x * v x) =
      fun y => chartPushedRaw I α u y * chartPushedRaw I α v y := by
  funext y
  by_cases hy : y ∈ chartTargetEuclid (I := I) α
  · simp only [chartPushedRaw_apply_of_mem _ _ hy]
  · simp only [chartPushedRaw_apply_of_notMem _ _ hy, zero_mul]

omit [IsManifold I ∞ M] in
/-- Extension by zero takes restriction inside a chart to restriction to its image. -/
lemma chartPushedRaw_indicator (α : M) {K : Set M} (hK : K ⊆ (chartAt H α).source)
    (u : M → ℝ) :
    chartPushedRaw I α (K.indicator u) =
      (toEuclidean '' (extChartAt I α '' K)).indicator (chartPushedRaw I α u) := by
  funext y
  by_cases hy : y ∈ chartTargetEuclid (I := I) α
  · obtain ⟨z, hz, rfl⟩ := hy
    have ht : toEuclidean z ∈ chartTargetEuclid (I := I) α := ⟨z, hz, rfl⟩
    have hm : toEuclidean z ∈ toEuclidean '' (extChartAt I α '' K) ↔
        (extChartAt I α).symm z ∈ K := by
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
        rwa [← (toEuclidean (E := E)).injective he, (extChartAt I α).left_inv (by
          rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source]
          exact hK hx)]
      · exact fun hx => ⟨z, ⟨_, hx, (extChartAt I α).right_inv hz⟩, rfl⟩
    rw [chartPushedRaw_apply_of_mem _ _ ht, (toEuclidean (E := E)).symm_apply_apply]
    by_cases hx : (extChartAt I α).symm z ∈ K
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hm.mpr hx),
        chartPushedRaw_apply_of_mem _ _ ht, (toEuclidean (E := E)).symm_apply_apply]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hm.mp hx)]
  · rw [chartPushedRaw_apply_of_notMem _ _ hy]
    simp only [Set.indicator, chartPushedRaw_apply_of_notMem _ _ hy, ite_self]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma extChartAt_target_measurableSet (α : M) :
    MeasurableSet (extChartAt I α).target :=
  DifferentialGeometry.Integral.Measure.measurableSet_extChartAt_target
    (I := I) (M := M) α

private abbrev EuclN (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma toEuclidean_measurableEmbedding :
    MeasurableEmbedding (toEuclidean : E → EuclN E) :=
  (toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv.measurableEmbedding

omit [IsManifold I ∞ M] in
lemma chartTargetEuclid_measurableSet (α : M) :
    MeasurableSet (chartTargetEuclid (I := I) (M := M) α) := by
  unfold chartTargetEuclid
  have hT : MeasurableSet (extChartAt I α).target :=
    extChartAt_target_measurableSet (I := I) (M := M) α
  exact (toEuclidean_measurableEmbedding (E := E)).measurableSet_image.mpr hT

omit [IsManifold I ∞ M] in
lemma chartTargetEuclid_eq_preimage_symm (α : M) :
    chartTargetEuclid (I := I) (M := M) α =
      (toEuclidean (E := E)).symm ⁻¹' (extChartAt I α).target := by
  unfold chartTargetEuclid
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, fun hy => ⟨toEuclidean.symm y, hy, ?_⟩⟩
  · simp only [Set.mem_preimage]
    rw [← hxy, ContinuousLinearEquiv.symm_apply_apply]
    exact hx
  · exact (toEuclidean (E := E)).apply_symm_apply y

omit [IsManifold I ∞ M] in
lemma symm_toEuclidean_symm_mem_chartAtSource (α : M)
    {y : EuclN E}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
      (chartAt H α).source := by
  rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
  have hsource : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
      (extChartAt I α).source :=
    (extChartAt I α).map_target hy
  rwa [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
    (I := I) (M := M)] at hsource

omit [IsManifold I ∞ M] in
lemma continuousOn_symm_toEuclideanSymm (α : M) :
    ContinuousOn
      (fun y : EuclN E =>
        (extChartAt I α).symm ((toEuclidean (E := E)).symm y))
      (chartTargetEuclid (I := I) (M := M) α) := by
  have hy_target : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
      (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    intro y hy
    rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
    exact hy
  exact (continuousOn_extChartAt_symm (I := I) α).comp
    (toEuclidean (E := E)).symm.continuous.continuousOn hy_target

omit [IsManifold I ∞ M] in
lemma chartPushedRaw_measurable (α : M) {F : M → ℝ}
    (hF_meas : Measurable F) :
    Measurable (chartPushedRaw I α F) := by
  classical
  have ht := chartTargetEuclid_measurableSet (I := I) α
  have hm := (continuousOn_symm_toEuclideanSymm (I := I) α).measurable_piecewise
    (continuousOn_const (c := α)) ht
  convert (hF_meas.comp hm).indicator ht using 1
  ext y
  by_cases hy : y ∈ chartTargetEuclid (I := I) α <;>
    simp [hy]

theorem mdifferentiableAt_of_chartPushedRaw_differentiableAt (α : M) {f : M → ℝ} {x : M}
    (hx : x ∈ (chartAt H α).source)
    (hf : DifferentiableAt ℝ (chartPushedRaw (I := I) (M := M) α f)
      ((toEuclidean (E := E)) (extChartAt I α x))) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) f x := by
  let coord : M → EuclN E := fun y =>
    (toEuclidean (E := E)) (extChartAt I α y)
  have hext : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I α) x :=
    mdifferentiableAt_extChartAt hx
  have hcoord : MDifferentiableAt I 𝓘(ℝ, EuclN E) coord x := by
    change MDifferentiableAt I 𝓘(ℝ, EuclN E)
      ((toEuclidean (E := E)) ∘ extChartAt I α) x
    exact (toEuclidean (E := E)).differentiable.differentiableAt.comp_mdifferentiableAt hext
  have hf' : DifferentiableAt ℝ
      (chartPushedRaw (I := I) (M := M) α f) (coord x) := by
    simpa only [coord] using hf
  have hcomp : MDifferentiableAt I 𝓘(ℝ, ℝ)
      ((chartPushedRaw (I := I) (M := M) α f) ∘ coord) x :=
    hf'.comp_mdifferentiableAt hcoord
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H α).open_source.mem_nhds hx] with y hy
  have hy_ext : y ∈ (extChartAt I α).source := by
    rwa [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
      (I := I) (M := M)]
  have hy_target : extChartAt I α y ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hy_ext
  have hy_eucl : coord y ∈ chartTargetEuclid (I := I) (M := M) α := by
    exact ⟨extChartAt I α y, hy_target, rfl⟩
  rw [Function.comp_apply,
    chartPushedRaw_apply_of_mem (I := I) (M := M) α f hy_eucl]
  simp only [coord, ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I α).left_inv hy_ext]

private instance modelHaar_map_toEuclidean_isAddHaarMeasure :
    MeasureTheory.Measure.IsAddHaarMeasure
      (Measure.map (toEuclidean : E ≃L[ℝ] EuclN E)
        (DifferentialGeometry.Integral.Measure.modelHaar (E := E))) :=
  ContinuousLinearEquiv.isAddHaarMeasure_map
    (toEuclidean : E ≃L[ℝ] EuclN E)
    (DifferentialGeometry.Integral.Measure.modelHaar (E := E))

noncomputable def euclideanHaarFactor (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ℝ≥0 :=
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  MeasureTheory.Measure.addHaarScalarFactor
    (Measure.map (toEuclidean : E → EuclN E)
      (DifferentialGeometry.Integral.Measure.modelHaar (E := E)))
    (volume : Measure (EuclN E))

/-- The model measure uses the inverse image of the standard orthonormal basis. -/
lemma euclideanHaarFactor_eq_one : euclideanHaarFactor E = 1 := by
  simp only [euclideanHaarFactor,
    DifferentialGeometry.Integral.Measure.map_toEuclidean_modelHaar_eq_volume,
    Measure.addHaarScalarFactor_self]

lemma euclideanHaarFactor_pos :
    0 < euclideanHaarFactor E :=
  MeasureTheory.Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

lemma euclideanHaarFactor_ne_zero :
    euclideanHaarFactor E ≠ 0 :=
  ne_of_gt euclideanHaarFactor_pos

lemma euclideanHaarFactor_ennreal_ne_zero :
    (euclideanHaarFactor E : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast euclideanHaarFactor_ne_zero

lemma euclideanHaarFactor_ennreal_ne_top :
    (euclideanHaarFactor E : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top

omit [IsManifold I ∞ M] in
open DifferentialGeometry.Integral.Measure in
lemma measurePreserving_chartTargetEuclid (α : M) :
    MeasurePreserving (toEuclidean (E := E)).symm
      (volume.restrict (chartTargetEuclid (I := I) α))
      ((modelHaar (E := E)).restrict (extChartAt I α).target) := by
  rw [chartTargetEuclid_eq_preimage_symm]
  exact measurePreserving_toEuclidean_symm_modelHaar.restrict_preimage_emb
    (toEuclidean (E := E)).symm.toHomeomorph.measurableEmbedding _

open DifferentialGeometry.Integral.Measure in
lemma chartLocalMeasure_lintegral_eq_chartTargetEuclid
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M)
    {F : M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂(DifferentialGeometry.Integral.Measure.chartLocalMeasure (I := I) g α) =
      (euclideanHaarFactor E : ℝ≥0∞) *
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
              (DifferentialGeometry.Integral.Measure.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          ∂(volume : Measure (EuclN E)) := by
  rw [euclideanHaarFactor_eq_one, ENNReal.coe_one, one_mul, chartLocalMeasure_lintegral g α hF]
  exact ((measurePreserving_chartTargetEuclid (I := I) α).lintegral_comp_emb
    (toEuclidean (E := E)).symm.toHomeomorph.measurableEmbedding
    (fun y ↦ ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)) *
      F ((extChartAt I α).symm y))).symm

open DifferentialGeometry.Integral.Measure in
lemma ae_chart_of_volume
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M)
    {P : EuclN E → Prop} (hP : MeasurableSet {y | P y})
    (h : ∀ᵐ y ∂(volume : Measure (EuclN E)), P y) :
    ∀ᵐ x ∂(DifferentialGeometry.Integral.Measure.chartLocalMeasure (I := I) g α),
      x ∈ (chartAt H α).source →
        P ((toEuclidean (E := E)) (extChartAt I α x)) := by
  exact ae_chart_of_haar g α
    (P := fun y ↦ P (toEuclidean y))
    (hP.preimage (toEuclidean (E := E)).continuous.measurable)
    (measurePreserving_toEuclidean_modelHaar.quasiMeasurePreserving.ae h)

lemma chartDensity_pos_on_target
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M)
    {y : E} (hy : y ∈ (extChartAt I α).target) :
    0 < DifferentialGeometry.Integral.Measure.chartDensity g α
      ((extChartAt I α).symm y) := by
  apply DifferentialGeometry.Integral.Measure.chartDensity_pos
  rw [DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source
    (I := I) (M := M)]
  have hsource : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hy
  rwa [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
    (I := I) (M := M)] at hsource

lemma chartDensity_symm_continuousOn_target
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M) :
    ContinuousOn
      (fun y : E =>
        DifferentialGeometry.Integral.Measure.chartDensity g α
          ((extChartAt I α).symm y))
      (extChartAt I α).target := by
  refine (DifferentialGeometry.Integral.Measure.chartDensity_continuousOn
      (I := I) (M := M) g α).comp (continuousOn_extChartAt_symm (I := I) α) ?_
  intro y hy
  have hsource : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hy
  rwa [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
    (I := I) (M := M)] at hsource

lemma exists_sup_chartDensity_on_compact_pos
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK_compact : IsCompact K) (hKne : K.Nonempty)
    (hK_sub : K ⊆ (extChartAt I α).target) :
    ∃ M_sup : ℝ, 0 < M_sup ∧ ∀ y ∈ K,
      DifferentialGeometry.Integral.Measure.chartDensity g α
        ((extChartAt I α).symm y) ≤ M_sup := by
  classical
  have hdens_cont : ContinuousOn
      (fun y : E =>
        DifferentialGeometry.Integral.Measure.chartDensity g α
          ((extChartAt I α).symm y)) K :=
    (chartDensity_symm_continuousOn_target (I := I) (M := M) g α).mono hK_sub
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
    hK_compact.exists_isMaxOn hKne hdens_cont
  refine ⟨DifferentialGeometry.Integral.Measure.chartDensity g α
    ((extChartAt I α).symm y₀),
    chartDensity_pos_on_target (I := I) (M := M) g α (hK_sub hy₀_mem),
    fun y hy => hy₀_max hy⟩

lemma exists_inf_chartDensity_on_compact
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK_compact : IsCompact K) (hKne : K.Nonempty)
    (hK_sub : K ⊆ (extChartAt I α).target) :
    ∃ M_inf : ℝ, 0 < M_inf ∧ ∀ y ∈ K,
      M_inf ≤ DifferentialGeometry.Integral.Measure.chartDensity g α
        ((extChartAt I α).symm y) := by
  classical
  have hdens_cont : ContinuousOn
      (fun y : E =>
        DifferentialGeometry.Integral.Measure.chartDensity g α
          ((extChartAt I α).symm y)) K :=
    (chartDensity_symm_continuousOn_target (I := I) (M := M) g α).mono hK_sub
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
    hK_compact.exists_isMinOn hKne hdens_cont
  refine ⟨DifferentialGeometry.Integral.Measure.chartDensity g α
    ((extChartAt I α).symm y₀),
    chartDensity_pos_on_target (I := I) (M := M) g α (hK_sub hy₀_mem),
    fun y hy => hy₀_min hy⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma image_extChartAt_tsupport_compact_subset_target
    [CompactSpace M] {u : M → ℝ} {α : M}
    (hu_support : tsupport u ⊆ (chartAt H α).source) :
    IsCompact ((extChartAt I α) '' (tsupport u)) ∧
      (extChartAt I α) '' (tsupport u) ⊆ (extChartAt I α).target := by
  refine ⟨?_, ?_⟩
  · have hsub : tsupport u ⊆ (extChartAt I α).source := by
      intro x hx
      rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
        (I := I) (M := M)]
      exact hu_support hx
    have hcont : ContinuousOn (extChartAt I α) (tsupport u) :=
      (continuousOn_extChartAt α).mono hsub
    exact ((isClosed_tsupport _).isCompact).image_of_continuousOn hcont
  · rintro y ⟨x, hx, rfl⟩
    have hxsrc : x ∈ (extChartAt I α).source := by
      rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
        (I := I) (M := M)]
      exact hu_support hx
    exact (extChartAt I α).map_source hxsrc

omit [IsManifold I ∞ M] in
lemma image_toEuclidean_extChartAt_tsupport_compact
    [CompactSpace M] {u : M → ℝ} {α : M}
    (hu_support : tsupport u ⊆ (chartAt H α).source) :
    IsCompact (toEuclidean ''
      ((extChartAt I α) '' (tsupport (u : M → ℝ)))) :=
  ((image_extChartAt_tsupport_compact_subset_target (I := I) (M := M)
    (u := u) (α := α) hu_support).1).image (toEuclidean (E := E)).continuous

omit [IsManifold I ∞ M] in
lemma image_toEuclidean_extChartAt_tsupport_subset_chartTargetEuclid
    {u : M → ℝ} {α : M}
    (hu_support : tsupport u ⊆ (chartAt H α).source) :
    toEuclidean ''
      ((extChartAt I α) '' (tsupport (u : M → ℝ))) ⊆
      chartTargetEuclid (I := I) (M := M) α := by
  rintro y ⟨z, hz, rfl⟩
  rcases hz with ⟨x, hx, hxz⟩
  refine ⟨z, ?_, rfl⟩
  rw [← hxz]
  have hxsrc : x ∈ (extChartAt I α).source := by
    rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
      (I := I) (M := M)]
    exact hu_support hx
  exact (extChartAt I α).map_source hxsrc

omit [IsManifold I ∞ M] in
lemma chartPushedRaw_eq_zero_off_image_tsupport
    {u : M → ℝ} (α : M)
    {y : EuclN E} (hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α)
    (hy_off : y ∉ toEuclidean '' ((extChartAt I α) '' (tsupport u))) :
    chartPushedRaw I α u y = 0 := by
  classical
  obtain ⟨z, hz_target, hzy⟩ := hy_target
  have hsymm_source : (extChartAt I α).symm z ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hz_target
  have hz_eq : (extChartAt I α) ((extChartAt I α).symm z) = z :=
    (extChartAt I α).right_inv hz_target
  have hy_symm : (toEuclidean (E := E)).symm y = z := by
    rw [← hzy]; exact (toEuclidean (E := E)).symm_apply_apply z
  have hy_target' : y ∈ chartTargetEuclid (I := I) (M := M) α := ⟨z, hz_target, hzy⟩
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α u hy_target']
  rw [hy_symm]
  by_contra hu_ne
  apply hy_off
  refine ⟨z, ⟨(extChartAt I α).symm z, ?_, hz_eq⟩, hzy⟩
  exact subset_tsupport _ (Function.mem_support.mpr hu_ne)

omit [IsManifold I ∞ M] in
lemma tsupport_chartPushedRaw_subset_image [CompactSpace M] {α : M} {u : M → ℝ}
    (hs : tsupport u ⊆ (chartAt H α).source) :
    tsupport (chartPushedRaw I α u) ⊆ toEuclidean '' (extChartAt I α '' tsupport u) := by
  refine closure_minimal ?_ (image_toEuclidean_extChartAt_tsupport_compact (I := I) hs).isClosed
  intro y hy
  by_contra h
  apply hy
  by_cases ht : y ∈ chartTargetEuclid (I := I) α
  · exact chartPushedRaw_eq_zero_off_image_tsupport α ht h
  · exact chartPushedRaw_apply_of_notMem α u ht

omit [IsManifold I ∞ M] in
lemma tsupport_chartPushedRaw_subset_chartImage [CompactSpace M] (α : M) {u : M → ℝ}
    (hs : tsupport u ⊆ (chartAt H α).source) :
    tsupport (chartPushedRaw I α u) ⊆ (fun x => toEuclidean (extChartAt I α x)) '' tsupport u := by
  simpa only [Set.image_image] using tsupport_chartPushedRaw_subset_image (I := I) hs

lemma lintegral_enorm_pow_riemannianMeasure_eq_chartLocalMeasure_of_supportIn
    [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M)
    {u : M → ℝ} (hu_meas : Measurable u)
    (hu_support : tsupport u ⊆ (chartAt H α).source)
    {p : ℝ} (hp_pos : 0 < p) :
    ∫⁻ x, ‖u x‖ₑ ^ p
        ∂(DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)) =
      ∫⁻ x, ‖u x‖ₑ ^ p
        ∂(DifferentialGeometry.Integral.Measure.chartLocalMeasure (I := I) g α) := by
  classical
  apply riemannianMeasure_lintegral_eq_chartLocalMeasure_of_supportIn (I := I) (M := M) g α
  · exact (hu_meas.enorm).pow_const p
  · intro x hx
    have hx_notsupp : x ∉ tsupport u := fun hcontra => hx (hu_support hcontra)
    have hu_x_zero : u x = 0 := image_eq_zero_of_notMem_tsupport hx_notsupp
    rw [hu_x_zero]
    rw [enorm_zero, ENNReal.zero_rpow_of_pos hp_pos]

lemma lintegral_enorm_pow_riemannianMeasure_eq_const_mul_chartTargetEuclid
    [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M)
    {u : M → ℝ} (hu_meas : Measurable u)
    (hu_support : tsupport u ⊆ (chartAt H α).source)
    {p : ℝ} (hp_pos : 0 < p) :
    ∫⁻ x, ‖u x‖ₑ ^ p
        ∂(DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)) =
      (euclideanHaarFactor E : ℝ≥0∞) *
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
              (DifferentialGeometry.Integral.Measure.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ‖chartPushedRaw I α u y‖ₑ ^ p
          ∂(volume : Measure (EuclN E)) := by
  classical
  rw [lintegral_enorm_pow_riemannianMeasure_eq_chartLocalMeasure_of_supportIn
      (I := I) (M := M) g α hu_meas hu_support hp_pos]
  rw [chartLocalMeasure_lintegral_eq_chartTargetEuclid (I := I) (M := M) g α
    (F := fun x => ‖u x‖ₑ ^ p) ((hu_meas.enorm).pow_const p)]
  congr 1
  refine MeasureTheory.setLIntegral_congr_fun
    (chartTargetEuclid_measurableSet (I := I) (M := M) α) ?_
  intro y hy
  change ENNReal.ofReal _ * ‖u ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ₑ ^ p =
    ENNReal.ofReal _ * ‖chartPushedRaw I α u y‖ₑ ^ p
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α u hy]

open DifferentialGeometry.Integral.Measure in
/-- On a fixed compact subset of the chart, one constant works for both directions,
every supported function and every positive power. -/
theorem lintegral_chartPushedRaw_bounds [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K) (hsub : K ⊆ (extChartAt I α).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : M → ℝ}, Measurable u →
      tsupport u ⊆ (chartAt H α).source → extChartAt I α '' tsupport u ⊆ K →
      ∀ {p : ℝ}, 0 < p →
      let J := ∫⁻ x, ‖u x‖ₑ ^ p ∂riemannianVolumeMeasure I M g
      let L := ∫⁻ y in chartTargetEuclid (I := I) α, ‖chartPushedRaw I α u y‖ₑ ^ p
      J ≤ ENNReal.ofReal C * L ∧ L ≤ ENNReal.ofReal C * J := by
  obtain ⟨C, hC, hb⟩ := hK.exists_pos_mul_bounds
    ((chartDensity_symm_continuousOn_target g α).mono hsub)
    (fun _ hx ↦ chartDensity_pos_on_target g α (hsub hx))
  refine ⟨C, hC, ?_⟩
  intro u hu hs huK p hp
  have he := lintegral_enorm_pow_riemannianMeasure_eq_const_mul_chartTargetEuclid g α hu hs hp
  rw [euclideanHaarFactor_eq_one, ENNReal.coe_one, one_mul] at he
  dsimp only [riemannianVolumeMeasure]
  rw [he]
  apply lintegral_mul_bounds hC.le
  filter_upwards [ae_restrict_mem (chartTargetEuclid_measurableSet (I := I) α)] with y hy hne
  apply hb
  by_contra hn
  have hoff : y ∉ toEuclidean '' ((extChartAt I α) '' tsupport u) := by
    rintro ⟨z, hz, rfl⟩
    exact hn (by simpa using huK hz)
  exact hne (by rw [chartPushedRaw_eq_zero_off_image_tsupport α hy hoff,
    enorm_zero, ENNReal.zero_rpow_of_pos hp])

open DifferentialGeometry.Integral.Measure in
/-- The same constant controls the two chart seminorms for every finite positive exponent. -/
theorem eLpNorm_chartPushedRaw_bounds [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K) (hsub : K ⊆ (extChartAt I α).target)
    {p : ℝ≥0∞} (hp : p ≠ 0) (ht : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : M → ℝ}, Measurable u →
      tsupport u ⊆ (chartAt H α).source → extChartAt I α '' tsupport u ⊆ K →
      let J := eLpNorm u p (riemannianVolumeMeasure I M g)
      let L := eLpNorm (chartPushedRaw I α u) p
        (volume.restrict (chartTargetEuclid (I := I) α))
      J ≤ ENNReal.ofReal C * L ∧ L ≤ ENNReal.ofReal C * J := by
  obtain ⟨C, hC, hb⟩ := lintegral_chartPushedRaw_bounds g α hK hsub
  refine ⟨C ^ (1 / p.toReal), Real.rpow_pos_of_pos hC _, ?_⟩
  intro u hu hs huK
  have h := hb hu hs huK (ENNReal.toReal_pos hp ht)
  have hm := chartPushedRaw_measurable (I := I) α hu
  rw [← ENNReal.ofReal_rpow_of_pos hC]
  exact ⟨eLpNorm_le_mul_of_lintegral_rpow_le_mul hp ht hu.aestronglyMeasurable
      hm.aestronglyMeasurable h.1,
    eLpNorm_le_mul_of_lintegral_rpow_le_mul hp ht hm.aestronglyMeasurable
      hu.aestronglyMeasurable h.2⟩

theorem lintegral_riemannianMeasure_le_const_mul_lintegral_chartPushedRaw
    [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M)
    {u : M → ℝ} (hu_meas : Measurable u)
    (hu_support : tsupport u ⊆ (chartAt H α).source)
    {p : ℝ} (hp_pos : 0 < p) :
    ∃ C_α : ℝ, 0 < C_α ∧
      ∫⁻ x, ‖u x‖ₑ ^ p
          ∂(DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M))
        ≤ ENNReal.ofReal C_α *
            ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
              ‖chartPushedRaw I α u y‖ₑ ^ p
              ∂(volume : Measure (EuclN E)) := by
  obtain ⟨hK_compact, hK_sub⟩ :=
    image_extChartAt_tsupport_compact_subset_target (I := I) hu_support
  obtain ⟨C, hC, hb⟩ := lintegral_chartPushedRaw_bounds g α hK_compact hK_sub
  exact ⟨C, hC, (hb hu_meas hu_support (Set.Subset.refl _) hp_pos).1⟩

theorem eLpNorm_riemannianMeasure_le_const_mul_eLpNorm_chartPushedRaw
    [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    {u : M → ℝ} (hu_meas : Measurable u)
    (hu_support : tsupport u ⊆ (chartAt H α).source) :
    ∃ C_α : ℝ, 0 < C_α ∧
      eLpNorm u p
          (DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M))
        ≤ ENNReal.ofReal C_α *
            eLpNorm (chartPushedRaw I α u) p
              ((volume : Measure (EuclN E)).restrict
                (chartTargetEuclid (I := I) (M := M) α)) := by
  obtain ⟨hK_compact, hK_sub⟩ :=
    image_extChartAt_tsupport_compact_subset_target (I := I) hu_support
  obtain ⟨C, hC, hb⟩ := eLpNorm_chartPushedRaw_bounds g α hK_compact hK_sub (ne_of_gt (lt_of_lt_of_le zero_lt_one hp_one)) hp_top
  exact ⟨C, hC, (hb hu_meas hu_support (Set.Subset.refl _)).1⟩

theorem lintegral_chartPushedRaw_le_const_mul_lintegral_riemannianMeasure
    [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M)
    {u : M → ℝ} (hu_meas : Measurable u)
    (hu_support : tsupport u ⊆ (chartAt H α).source)
    {p : ℝ} (hp_pos : 0 < p) :
    ∃ C_α : ℝ, 0 < C_α ∧
      ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ‖chartPushedRaw I α u y‖ₑ ^ p
          ∂(volume : Measure (EuclN E))
        ≤ ENNReal.ofReal C_α *
            ∫⁻ x, ‖u x‖ₑ ^ p
              ∂(DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
                  (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)) := by
  obtain ⟨hK_compact, hK_sub⟩ :=
    image_extChartAt_tsupport_compact_subset_target (I := I) hu_support
  obtain ⟨C, hC, hb⟩ := lintegral_chartPushedRaw_bounds g α hK_compact hK_sub
  exact ⟨C, hC, (hb hu_meas hu_support (Set.Subset.refl _) hp_pos).2⟩

theorem eLpNorm_chartPushedRaw_le_const_mul_eLpNorm_riemannianMeasure
    [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    {u : M → ℝ} (hu_meas : Measurable u)
    (hu_support : tsupport u ⊆ (chartAt H α).source) :
    ∃ C_α : ℝ, 0 < C_α ∧
      eLpNorm (chartPushedRaw I α u) p
          ((volume : Measure (EuclN E)).restrict
            (chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal C_α *
            eLpNorm u p
              (DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
                (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)) := by
  obtain ⟨hK_compact, hK_sub⟩ :=
    image_extChartAt_tsupport_compact_subset_target (I := I) hu_support
  obtain ⟨C, hC, hb⟩ := eLpNorm_chartPushedRaw_bounds g α hK_compact hK_sub (ne_of_gt (lt_of_lt_of_le zero_lt_one hp_one)) hp_top
  exact ⟨C, hC, (hb hu_meas hu_support (Set.Subset.refl _)).2⟩

theorem lintegral_riemannianMeasure_le_const_mul_lintegral_chartPushedRaw_uniform
    [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK_compact : IsCompact K) (_hK_ne : K.Nonempty)
    (hK_sub : K ⊆ (extChartAt I α).target) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ {u : M → ℝ}, Measurable u →
      tsupport u ⊆ (chartAt H α).source →
      (extChartAt I α) '' (tsupport u) ⊆ K →
      ∀ {p : ℝ}, 0 < p →
      ∫⁻ x, ‖u x‖ₑ ^ p
          ∂(DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M))
        ≤ ENNReal.ofReal C_K *
            ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
              ‖chartPushedRaw I α u y‖ₑ ^ p
              ∂(volume : Measure (EuclN E)) := by
  obtain ⟨C, hC, hb⟩ := lintegral_chartPushedRaw_bounds g α hK_compact hK_sub
  exact ⟨C, hC, fun hu hs hk ↦ fun hp ↦ (hb hu hs hk hp).1⟩

theorem eLpNorm_riemannianMeasure_le_const_mul_eLpNorm_chartPushedRaw_uniform
    [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK_compact : IsCompact K) (_hK_ne : K.Nonempty)
    (hK_sub : K ⊆ (extChartAt I α).target)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞)) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ {u : M → ℝ}, Measurable u →
      tsupport u ⊆ (chartAt H α).source →
      (extChartAt I α) '' (tsupport u) ⊆ K →
      eLpNorm u p
          (DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M))
        ≤ ENNReal.ofReal C_K *
            eLpNorm (chartPushedRaw I α u) p
              ((volume : Measure (EuclN E)).restrict
                (chartTargetEuclid (I := I) (M := M) α)) := by
  obtain ⟨C, hC, hb⟩ := eLpNorm_chartPushedRaw_bounds g α hK_compact hK_sub (ne_of_gt (lt_of_lt_of_le zero_lt_one hp_one)) hp_top
  exact ⟨C, hC, fun hu hs hk ↦ (hb hu hs hk).1⟩

theorem lintegral_chartPushedRaw_le_const_mul_lintegral_riemannianMeasure_uniform
    [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK_compact : IsCompact K) (_hK_ne : K.Nonempty)
    (hK_sub : K ⊆ (extChartAt I α).target) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ {u : M → ℝ}, Measurable u →
      tsupport u ⊆ (chartAt H α).source →
      (extChartAt I α) '' (tsupport u) ⊆ K →
      ∀ {p : ℝ}, 0 < p →
      ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ‖chartPushedRaw I α u y‖ₑ ^ p
          ∂(volume : Measure
            (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
        ≤ ENNReal.ofReal C_K *
            ∫⁻ x, ‖u x‖ₑ ^ p
              ∂(DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
                  (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)) := by
  obtain ⟨C, hC, hb⟩ := lintegral_chartPushedRaw_bounds g α hK_compact hK_sub
  exact ⟨C, hC, fun hu hs hk ↦ fun hp ↦ (hb hu hs hk hp).2⟩

theorem eLpNorm_chartPushedRaw_le_const_mul_eLpNorm_riemannianMeasure_uniform
    [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK_compact : IsCompact K) (_hK_ne : K.Nonempty)
    (hK_sub : K ⊆ (extChartAt I α).target)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞)) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ {u : M → ℝ}, Measurable u →
      tsupport u ⊆ (chartAt H α).source →
      (extChartAt I α) '' (tsupport u) ⊆ K →
      eLpNorm (chartPushedRaw I α u) p
          ((volume : Measure (EuclN E)).restrict
            (chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal C_K *
            eLpNorm u p
              (DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
                (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)) := by
  obtain ⟨C, hC, hb⟩ := eLpNorm_chartPushedRaw_bounds g α hK_compact hK_sub (ne_of_gt (lt_of_lt_of_le zero_lt_one hp_one)) hp_top
  exact ⟨C, hC, fun hu hs hk ↦ (hb hu hs hk).2⟩

open DifferentialGeometry.Integral.Measure in
/-- Almost-everywhere equality transfers to Euclidean coordinates without choosing
measurable representatives. -/
theorem chartPushedRaw_aeEq [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M) {u v : M → ℝ}
    (h : u =ᵐ[riemannianVolumeMeasure I M g] v) :
    chartPushedRaw I α u =ᵐ[volume.restrict (chartTargetEuclid (I := I) α)]
      chartPushedRaw I α v := by
  have he := DifferentialGeometry.Geometry.Measure.ae_extChartAt_symm_of_riemannianVolumeMeasure g α (P := fun x ↦ u x = v x) h
  have hm := (measurePreserving_chartTargetEuclid (I := I) α).quasiMeasurePreserving.ae he
  filter_upwards [hm, ae_restrict_mem (chartTargetEuclid_measurableSet (I := I) α)] with y hy hmem
  rw [chartPushedRaw_apply_of_mem _ _ hmem, chartPushedRaw_apply_of_mem _ _ hmem]
  exact hy

theorem chartPushedRaw_aeEq_of_ae_eq_riemannianMeasure
    [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M)
    {u v : M → ℝ}
    (_h_meas_u : Measurable u) (_h_meas_v : Measurable v)
    (h_ae : u =ᵐ[DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)] v) :
    chartPushedRaw I α u =ᵐ[
        (volume : Measure (EuclN E)).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      chartPushedRaw I α v := by
  exact chartPushedRaw_aeEq g α h_ae

theorem chartPushed_aeEq_of_ae_eq_riemannianMeasure
    [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M)
    {u v : M → ℝ}
    (h_meas_u : Measurable u) (h_meas_v : Measurable v)
    (h_ae : u =ᵐ[DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)] v) :
    chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u =ᵐ[
      (volume : Measure (EuclN E)).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α v := by
  classical
  have h_raw := chartPushedRaw_aeEq_of_ae_eq_riemannianMeasure (I := I) (M := M)
    g α h_meas_u h_meas_v h_ae
  have h_chartTarget_meas :
      MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_measurableSet (I := I) (M := M) α
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' h_chartTarget_meas]
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' h_chartTarget_meas] at h_raw
  filter_upwards [h_raw] with y hy hy_in
  unfold chartPushed
  have huv := hy hy_in
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α u hy_in] at huv
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α v hy_in] at huv
  rw [huv]

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
