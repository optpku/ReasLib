/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.Algebra.Support
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Geometry.Manifold.Metrizable
import ReasLib.Geometry.DifferentialGeometry.Topology.Manifold.InteriorBoundary

noncomputable section

open Bundle Manifold Set MeasureTheory Function
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry
namespace Integral
namespace Measure

theorem prod_mono
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {mu₁ mu₂ : Measure X} {nu₁ nu₂ : Measure Y}
    [SFinite mu₁] [SFinite mu₂] [SFinite nu₁] [SFinite nu₂]
    (hmu : mu₁ ≤ mu₂) (hnu : nu₁ ≤ nu₂) :
    mu₁.prod nu₁ ≤ mu₂.prod nu₂ := by
  calc
    mu₁.prod nu₁ ≤ mu₁.prod nu₂ := by
      apply Measure.le_iff.mpr
      intro s hs
      rw [Measure.prod_apply hs, Measure.prod_apply hs]
      exact lintegral_mono fun _ => hnu _
    _ ≤ mu₂.prod nu₂ := by
      apply Measure.le_iff.mpr
      intro s hs
      rw [Measure.prod_apply_symm hs, Measure.prod_apply_symm hs]
      exact lintegral_mono fun _ => hmu _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem chartLocalMeasure_compact_lt_top
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    {K : Set M} (hK : IsCompact K) (hKsub : K ⊆ (chartAt H x₀).source) :
    chartLocalMeasure (I := I) g x₀ K < (⊤ : ℝ≥0∞) := by
  have hs : K ⊆ (extChartAt I x₀).source := by rwa [extChartAt_source_eq_chartAt_source]
  have hc := hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) x₀).mono hs)
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn ((chartDensity_continuousOn g x₀).mono hKsub)).bddAbove
  rw [chartLocalMeasure_apply_of_subset_source g x₀ hK.measurableSet hKsub]
  refine lt_of_le_of_lt (b := ∫⁻ _ in (extChartAt I x₀) '' K,
      ENNReal.ofReal C ∂modelHaar (E := E)) ?_ (by
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.measure_lt_top)
  apply lintegral_mono_ae
  apply (ae_restrict_mem hc.measurableSet).mono
  rintro _ ⟨x, hx, rfl⟩
  rw [(extChartAt I x₀).left_inv (hs hx)]
  exact ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem _ hx))

/-- A continuous section supported in a compact part of a chart is integrable there. -/
theorem integrable_chartLocalMeasure_of_compactSupport_subset_chartSource
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    Integrable f (chartLocalMeasure (I := I) g α) := by
  have hμ := chartLocalMeasure_compact_lt_top g α hf_cs hf_support
  obtain ⟨C, hC⟩ := (show IsCompact (tsupport f) from hf_cs).exists_bound_of_continuousOn
    hf_cont.continuousOn
  have hi := IntegrableOn.of_bound hμ hf_cont.aestronglyMeasurable C
    ((ae_restrict_mem (isClosed_tsupport f).measurableSet).mono hC)
  exact hi.integrable_of_forall_notMem_eq_zero fun _ hx => image_eq_zero_of_notMem_tsupport hx

private lemma pou_term_zero_of_tsupport_disjoint
    (g : SmoothRiemannianMetric I M)
    (ρ : SmoothPartitionOfUnity M I M univ)
    {K : Set M} (hK : MeasurableSet K) (α : M)
    (hdisj : Disjoint K (tsupport (ρ α))) :
    ((chartLocalMeasure (I := I) g α).withDensity
        (fun x : M => ENNReal.ofReal (ρ α x))) K = 0 := by
  have hfmeas : Measurable (fun x : M => ENNReal.ofReal (ρ α x)) :=
    measurable_ofReal_pou_weight (I := I) (M := M) ρ α
  rw [withDensity_apply _ hK]
  refine MeasureTheory.setLIntegral_eq_zero hK (fun x hxK => ?_)
  have hxK_ts : x ∉ tsupport (ρ α) := by
    intro hx
    exact (Set.disjoint_left.mp hdisj hxK) hx
  have : ρ α x = 0 := by
    by_contra hne
    exact hxK_ts (subset_tsupport _ hne)
  simp [this]

private lemma pou_term_le_chartLocalMeasure
    (g : SmoothRiemannianMetric I M)
    (ρ : SmoothPartitionOfUnity M I M univ)
    {K : Set M} (hK : MeasurableSet K) (α : M) :
    ((chartLocalMeasure (I := I) g α).withDensity
        (fun x : M => ENNReal.ofReal (ρ α x))) K ≤
      chartLocalMeasure (I := I) g α (K ∩ tsupport (ρ α)) := by
  have htsup_closed : IsClosed (tsupport (ρ α)) := isClosed_tsupport _
  have htsup_meas : MeasurableSet (tsupport (ρ α)) := htsup_closed.measurableSet
  have hKts_meas : MeasurableSet (K ∩ tsupport (ρ α)) := hK.inter htsup_meas
  have hle_one : ∀ x : M, ENNReal.ofReal (ρ α x) ≤ (1 : ℝ≥0∞) := by
    intro x
    calc ENNReal.ofReal (ρ α x) ≤ ENNReal.ofReal 1 :=
          ENNReal.ofReal_le_ofReal (ρ.le_one α x)
      _ = 1 := ENNReal.ofReal_one
  have hρ_zero_off : ∀ x, x ∉ tsupport (ρ α) → ρ α x = 0 := by
    intro x hx
    by_contra hne
    exact hx (subset_tsupport _ hne)
  rw [withDensity_apply _ hK]
  have hpt : ∀ x : M,
      ENNReal.ofReal (ρ α x) ≤ (tsupport (ρ α)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ tsupport (ρ α)
    · rw [Set.indicator_of_mem hx]; exact hle_one x
    · rw [Set.indicator_of_notMem hx, hρ_zero_off x hx, ENNReal.ofReal_zero]
  calc
    ∫⁻ x in K, ENNReal.ofReal (ρ α x) ∂ chartLocalMeasure (I := I) g α
        ≤ ∫⁻ x in K, (tsupport (ρ α)).indicator (fun _ => (1 : ℝ≥0∞)) x
            ∂ chartLocalMeasure (I := I) g α := by
          refine MeasureTheory.setLIntegral_mono_ae
            ((measurable_const).indicator htsup_meas).aemeasurable ?_
          exact Filter.Eventually.of_forall (fun x _ => hpt x)
      _ = chartLocalMeasure (I := I) g α (K ∩ tsupport (ρ α)) := by
          rw [lintegral_indicator htsup_meas, Measure.restrict_restrict htsup_meas,
              setLIntegral_const, one_mul, Set.inter_comm]

theorem vol_le_tsum_support
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {S : Set M} (hS : MeasurableSet S) :
    riemannianVolumeMeasure (I := I) (M := M) g S ≤
      ∑' α : M, chartLocalMeasure (I := I) g α (S ∩ tsupport (chartAtlasPOU I M α)) := by
  rw [riemannianVolumeMeasure_def, riemannianMeasure_def, Measure.sum_apply _ hS]
  exact ENNReal.tsum_le_tsum
    (fun α => pou_term_le_chartLocalMeasure g (chartAtlasPOU I M) hS α)

theorem vol_le_tsum_chart
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {S : Set M} (hS : MeasurableSet S) :
    riemannianVolumeMeasure (I := I) (M := M) g S ≤
      ∑' α : M, chartLocalMeasure (I := I) g α S :=
  (vol_le_tsum_support g hS).trans
    (ENNReal.tsum_le_tsum (fun _ => measure_mono Set.inter_subset_left))

theorem riemannianMeasure_compact_lt_top
    [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (ρ : SmoothPartitionOfUnity M I M univ)
    (hρ : ρ.IsSubordinate (fun α : M => (chartAt H α).source))
    {K : Set M} (hK : IsCompact K) :
    riemannianMeasure (I := I) g ρ K < (⊤ : ℝ≥0∞) := by
  classical
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hdecomp : riemannianMeasure (I := I) g ρ K =
      ∑' α : M, ((chartLocalMeasure (I := I) g α).withDensity
          (fun x : M => ENNReal.ofReal (ρ α x))) K := by
    rw [riemannianMeasure_def, Measure.sum_apply _ hKmeas]
  rw [hdecomp]
  set S : Set M := {α | (tsupport (ρ α) ∩ K).Nonempty} with hS_def
  have hlf_ts : LocallyFinite (fun α : M => tsupport (ρ α)) := ρ.locallyFinite.closure
  have hS_fin : S.Finite := hlf_ts.finite_nonempty_inter_compact hK
  have hzero_off : ∀ α, α ∉ S →
      ((chartLocalMeasure (I := I) g α).withDensity
          (fun x : M => ENNReal.ofReal (ρ α x))) K = 0 := by
    intro α hα
    have hdisj : Disjoint K (tsupport (ρ α)) := by
      rw [Set.disjoint_iff_inter_eq_empty, Set.inter_comm]
      simp only [hS_def, Set.mem_ofPred_eq, Set.not_nonempty_iff_eq_empty] at hα
      exact hα
    exact pou_term_zero_of_tsupport_disjoint (I := I) (M := M) g ρ hKmeas α hdisj
  have htsum_eq : ∑' α : M, ((chartLocalMeasure (I := I) g α).withDensity
          (fun x : M => ENNReal.ofReal (ρ α x))) K =
        ∑ α ∈ hS_fin.toFinset, ((chartLocalMeasure (I := I) g α).withDensity
          (fun x : M => ENNReal.ofReal (ρ α x))) K := by
    refine tsum_eq_sum (s := hS_fin.toFinset) ?_
    intro α hα
    refine hzero_off α ?_
    intro hαS
    exact hα (hS_fin.mem_toFinset.mpr hαS)
  rw [htsum_eq]
  refine ENNReal.sum_lt_top.mpr ?_
  intro α _
  have hKts_compact : IsCompact (K ∩ tsupport (ρ α)) :=
    hK.inter_right (isClosed_tsupport _)
  have hKts_sub : K ∩ tsupport (ρ α) ⊆ (chartAt H α).source := by
    intro x hx
    exact hρ α hx.2
  have hbound := pou_term_le_chartLocalMeasure
    (I := I) (M := M) g ρ hKmeas α
  exact lt_of_le_of_lt hbound
    (chartLocalMeasure_compact_lt_top (I := I) (M := M) g α hKts_compact hKts_sub)

theorem riemannianMeasure_isFiniteMeasureOnCompacts
    [T2Space M] (g : SmoothRiemannianMetric I M)
    (ρ : SmoothPartitionOfUnity M I M univ)
    (hρ : ρ.IsSubordinate (fun α : M => (chartAt H α).source)) :
    IsFiniteMeasureOnCompacts (riemannianMeasure (I := I) g ρ) :=
  ⟨fun _K hK => riemannianMeasure_compact_lt_top (I := I) (M := M) g ρ hρ hK⟩

theorem riemannianVolumeMeasure_isFiniteMeasureOnCompacts
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [riemannianVolumeMeasure_def]
  exact riemannianMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
    (chartAtlasPOU I M) (chartAtlasPOU_isSubordinate I M)

theorem locallyCompactSpace_of_chartedSpace
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Module.Finite ℝ E]
    (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    LocallyCompactSpace M := by
  have _hE : ProperSpace E := FiniteDimensional.proper ℝ E
  have _hH : LocallyCompactSpace H := I.locallyCompactSpace
  exact ChartedSpace.locallyCompactSpace H M

theorem riemannianMeasure_isLocallyFiniteMeasure
    [T2Space M] (g : SmoothRiemannianMetric I M)
    (ρ : SmoothPartitionOfUnity M I M univ)
    (hρ : ρ.IsSubordinate (fun α : M => (chartAt H α).source)) :
    IsLocallyFiniteMeasure (riemannianMeasure (I := I) g ρ) :=
  haveI : IsFiniteMeasureOnCompacts (riemannianMeasure (I := I) g ρ) :=
    riemannianMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g ρ hρ
  haveI : LocallyCompactSpace M :=
    locallyCompactSpace_of_chartedSpace E H I M
  inferInstance

theorem riemannianVolumeMeasure_isLocallyFiniteMeasure
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    IsLocallyFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [riemannianVolumeMeasure_def]
  exact riemannianMeasure_isLocallyFiniteMeasure (I := I) (M := M) g
    (chartAtlasPOU I M) (chartAtlasPOU_isSubordinate I M)

theorem riemannianMeasure_sigmaFinite
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (ρ : SmoothPartitionOfUnity M I M univ)
    (hρ : ρ.IsSubordinate (fun α : M => (chartAt H α).source)) :
    SigmaFinite (riemannianMeasure (I := I) g ρ) :=
  haveI : IsFiniteMeasureOnCompacts (riemannianMeasure (I := I) g ρ) :=
    riemannianMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g ρ hρ
  SigmaFinite.of_isFiniteMeasureOnCompacts _

theorem riemannianVolumeMeasure_sigmaFinite
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    SigmaFinite (riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [riemannianVolumeMeasure_def]
  exact riemannianMeasure_sigmaFinite (I := I) (M := M) g
    (chartAtlasPOU I M) (chartAtlasPOU_isSubordinate I M)

theorem riemannianMeasure_isFiniteMeasure_of_compactSpace
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (ρ : SmoothPartitionOfUnity M I M univ)
    (hρ : ρ.IsSubordinate (fun α : M => (chartAt H α).source)) :
    IsFiniteMeasure (riemannianMeasure (I := I) g ρ) := by
  have : IsFiniteMeasureOnCompacts (riemannianMeasure (I := I) g ρ) :=
    riemannianMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g ρ hρ
  infer_instance

theorem riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [riemannianVolumeMeasure_def]
  exact riemannianMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
    (chartAtlasPOU I M) (chartAtlasPOU_isSubordinate I M)

/-- A chart measure charges every neighborhood of every point of its source,
including boundary points, by density of the manifold interior. -/
theorem chartLocalMeasure_pos_of_mem_nhds
    (g : SmoothRiemannianMetric I M) (α : M) {x : M} (hx : x ∈ (chartAt H α).source)
    {V : Set M} (hV : V ∈ 𝓝 x) : 0 < chartLocalMeasure g α V := by
  obtain ⟨U, hUV, hU, hxU⟩ := mem_nhds_iff.mp hV
  refine lt_of_lt_of_le ?_ (measure_mono hUV)
  obtain ⟨z, ⟨hzU, hzs⟩, hzi⟩ := (I.dense_interior (M := M)).inter_open_nonempty _
    (hU.inter (chartAt H α).open_source) ⟨x, hxU, hx⟩
  have hzt : extChartAt I α z ∈ interior (extChartAt I α).target :=
    (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H α) hzs).mp hzi
  have hzs' : z ∈ (extChartAt I α).source := by rwa [extChartAt_source_eq_chartAt_source]
  have hi := (continuousOn_extChartAt_symm (I := I) α).continuousAt
    (mem_interior_iff_mem_nhds.mp hzt)
  have hu := hi.preimage_mem_nhds (hU.mem_nhds (by
    rw [(extChartAt I α).left_inv hzs']
    exact hzU))
  rw [pos_iff_ne_zero, Ne, chartLocalMeasure_apply_eq_zero_iff g α hU.measurableSet]
  exact ne_of_gt (MeasureTheory.Measure.measure_pos_of_mem_nhds _
    (Filter.inter_mem hu (mem_interior_iff_mem_nhds.mp hzt)))

theorem riemannianMeasure_isOpenPosMeasure
    (g : SmoothRiemannianMetric I M)
    (ρ : SmoothPartitionOfUnity M I M univ)
    (hρ : ρ.IsSubordinate (fun α : M => (chartAt H α).source)) :
    (riemannianMeasure (I := I) g ρ).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ => ?_⟩
  obtain ⟨α, hpos⟩ := ρ.exists_pos_of_mem (mem_univ x)
  have hs := hρ α (subset_tsupport _ (show x ∈ Function.support (ρ α) from hpos.ne'))
  refine ne_of_gt (lt_of_lt_of_le ?_ (chartLocalMeasure_withDensity_le_riemannianMeasure g ρ α U))
  rw [pos_iff_ne_zero, Ne, withDensity_apply_eq_zero'
    (measurable_ofReal_pou_weight (I := I) ρ α).aemeasurable]
  refine ne_of_gt (chartLocalMeasure_pos_of_mem_nhds g α hs
    (Filter.inter_mem ?_ (hU.mem_nhds hx)))
  exact ((ρ α).contMDiff.continuous.continuousAt.eventually (lt_mem_nhds hpos)).mono
    fun _ hy => (ENNReal.ofReal_pos.mpr hy).ne'

theorem riemannianVolumeMeasure_isOpenPosMeasure
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure (I := I) (M := M) g).IsOpenPosMeasure := by
  rw [riemannianVolumeMeasure_def]
  exact riemannianMeasure_isOpenPosMeasure (I := I) (M := M) g
    (chartAtlasPOU I M) (chartAtlasPOU_isSubordinate I M)

theorem riemannianMeasure_regular
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (ρ : SmoothPartitionOfUnity M I M univ)
    (hρ : ρ.IsSubordinate (fun α : M => (chartAt H α).source)) :
    MeasureTheory.Measure.Regular (riemannianMeasure (I := I) g ρ) := by
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have : IsLocallyFiniteMeasure (riemannianMeasure (I := I) g ρ) :=
    riemannianMeasure_isLocallyFiniteMeasure (I := I) (M := M) g ρ hρ
  exact MeasureTheory.Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

theorem riemannianVolumeMeasure_regular
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    MeasureTheory.Measure.Regular (riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [riemannianVolumeMeasure_def]
  exact riemannianMeasure_regular (I := I) (M := M) g
    (chartAtlasPOU I M) (chartAtlasPOU_isSubordinate I M)

end Measure
end Integral
end DifferentialGeometry
