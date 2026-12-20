/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Jacobian.ImageIntegralBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Parametric.Density
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance

noncomputable section

open Set Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [Module.Finite ℝ E] [T2Space M] [SigmaCompactSpace M] in
private lemma contDiffOn_extChartAt_comp
    {f : E → M} {U s : Set E} (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U)
    (hsU : s ⊆ U) (y₀ : M) (hs_chart : ∀ x ∈ s, f x ∈ (chartAt H y₀).source) :
    ContDiffOn ℝ 1 (fun x : E => extChartAt I y₀ (f x)) s := by
  exact contMDiffOn_iff_contDiffOn.mp
    ((contMDiffOn_extChartAt (I := I) (x := y₀) (n := 1)).comp (hf.mono hsU) hs_chart)

/-- Compute a partition-of-unity term once, using the same chart and density
in the general upper bound and in the injective change-of-variables formula. -/
private lemma pou_term_map
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hK : MeasurableSet K) (hKU : K ⊆ U)
    (hf : ContMDiffOn (modelWithCornersSelf ℝ E) I 1 f U)
    (himg : MeasurableSet (f '' K)) (a : M) :
    let lhs := ((chartLocalMeasure (I := I) g a).withDensity
      (fun y : M => ENNReal.ofReal (chartAtlasPOU I M a y))) (f '' K)
    let rhs := ∫⁻ x in K, ENNReal.ofReal (chartAtlasPOU I M a (f x)) *
      ENNReal.ofReal (paramDensity (I := I) g f x) ∂(modelHaar (E := E))
    lhs ≤ rhs ∧ (InjOn f K → lhs = rhs) := by
  classical
  let V := U ∩ f ⁻¹' (chartAt H a).source
  let Ka := K ∩ V
  let fa (x : E) := extChartAt I a (f x)
  let Wa (q : E) := ENNReal.ofReal (chartDensity g a ((extChartAt I a).symm q)) *
    ENNReal.ofReal (chartAtlasPOU I M a ((extChartAt I a).symm q))
  have hV : IsOpen V :=
    hf.continuousOn.isOpen_inter_preimage hU (chartAt H a).open_source
  have hKa : MeasurableSet Ka := hK.inter hV.measurableSet
  have hsrc {x : E} (hx : x ∈ V) : f x ∈ (extChartAt I a).source := by
    rw [extChartAt_source]
    exact hx.2
  have hcoord : ContDiffOn ℝ 1 fa V :=
    contDiffOn_extChartAt_comp (I := I) hf inter_subset_left a (fun _ hx => hx.2)
  have hd (x : E) (hx : x ∈ Ka) : HasFDerivWithinAt fa (fderiv ℝ fa x) Ka x :=
    ((hcoord.contDiffAt (hV.mem_nhds hx.2)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have ht : fa '' Ka ⊆ (extChartAt I a).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I a).map_source (hsrc hx.2)
  have hpou : Measurable (fun y : M => ENNReal.ofReal (chartAtlasPOU I M a y)) :=
    ENNReal.measurable_ofReal.comp (chartAtlasPOU I M a).contMDiff.continuous.measurable
  have heq : ∀ q ∈ (extChartAt I a).target,
      ENNReal.ofReal (chartDensity g a ((extChartAt I a).symm q)) *
        (f '' K).indicator (fun y => ENNReal.ofReal (chartAtlasPOU I M a y))
          ((extChartAt I a).symm q) = (fa '' Ka).indicator Wa q := by
    intro q hq
    have he : (extChartAt I a).symm q ∈ f '' K ↔ q ∈ fa '' Ka := by
      constructor
      · rintro ⟨x, hx, he⟩
        have hm := (extChartAt I a).map_target hq
        rw [extChartAt_source] at hm
        refine ⟨x, ⟨hx, hKU hx, show f x ∈ _ from he.symm ▸ hm⟩, ?_⟩
        exact (congrArg (extChartAt I a) he).trans ((extChartAt I a).right_inv hq)
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx.1, ((extChartAt I a).left_inv (hsrc hx.2)).symm⟩
    simp only [Set.indicator, he, Wa]
    split <;> simp
  have hweight : (∫⁻ x in Ka, ENNReal.ofReal |(fderiv ℝ fa x).det| * Wa (fa x)
      ∂(modelHaar (E := E))) = ∫⁻ x in K, ENNReal.ofReal (chartAtlasPOU I M a (f x)) *
        ENNReal.ofReal (paramDensity (I := I) g f x) ∂(modelHaar (E := E)) := by
    rw [show Ka = K ∩ V from rfl, inter_comm, ← setLIntegral_indicator hV.measurableSet]
    refine setLIntegral_congr_fun hK fun x hx => ?_
    by_cases hv : x ∈ V
    · have hmd := (hf.contMDiffAt (hU.mem_nhds (hKU hx))).mdifferentiableAt one_ne_zero
      have hbase : f x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
        rw [trivializationAt_baseSet_eq_chartAt_source (I := I) a]
        exact hv.2
      rw [Set.indicator_of_mem hv, paramDensity_eq_abs_det_mul_chartDensity_of_mdifferentiableAt
        (I := I) g f hmd a hbase, ENNReal.ofReal_mul (abs_nonneg _)]
      simp only [Wa, fa, (extChartAt I a).left_inv (hsrc hv)]
      ac_rfl
    · rw [Set.indicator_of_notMem hv]
      have hz : chartAtlasPOU I M a (f x) = 0 := by
        by_contra hn
        exact hv ⟨hKU hx, (chartAtlasPOU_isSubordinate I M) a
          (subset_tsupport _ (Function.mem_support.mpr hn))⟩
      rw [hz, ENNReal.ofReal_zero, zero_mul]
  rw [withDensity_apply _ himg, chartLocalMeasure_setLintegral_indicator
    (I := I) g a himg hpou, setLIntegral_congr_fun (measurableSet_extChartAt_target
      (I := I) a) heq, ← hweight]
  obtain ⟨hle, he⟩ := image_indicator_lintegral_area (modelHaar (E := E)) hKa hd Wa ht
  exact ⟨hle, fun hi => he fun _ hx _ hy h =>
    hi hx.1 hy.1 ((extChartAt I a).injOn (hsrc hx.2) (hsrc hy.2) h)⟩

private lemma tsum_setLIntegral_paramDensity
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hKmeas : MeasurableSet K) (hKU : K ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U) :
    (∑' a : M, ∫⁻ x in K,
      ENNReal.ofReal (chartAtlasPOU I M a (f x)) *
        ENNReal.ofReal (paramDensity (I := I) g f x) ∂(modelHaar (E := E))) =
      ∫⁻ x in K, ENNReal.ofReal (paramDensity (I := I) g f x)
        ∂(modelHaar (E := E)) := by
  classical
  have hfK : ContinuousOn f K := hf.continuousOn.mono hKU
  have hJacK : ContinuousOn (paramDensity (I := I) g f) K :=
    (continuousOn_paramDensity (I := I) g hU hf).mono hKU
  have hsm : ∀ a : M, AEMeasurable (fun x : E =>
      ENNReal.ofReal (chartAtlasPOU I M a (f x)) *
        ENNReal.ofReal (paramDensity (I := I) g f x))
      ((modelHaar (E := E)).restrict K) := by
    intro a
    have hpou : ContinuousOn (fun x : E => chartAtlasPOU I M a (f x)) K :=
      (chartAtlasPOU I M a).contMDiff.continuous.comp_continuousOn hfK
    have hreal : ContinuousOn (fun x : E =>
        chartAtlasPOU I M a (f x) * paramDensity (I := I) g f x) K :=
      hpou.mul hJacK
    have hae : AEMeasurable (fun x : E => ENNReal.ofReal
        (chartAtlasPOU I M a (f x) * paramDensity (I := I) g f x))
        ((modelHaar (E := E)).restrict K) :=
      (ENNReal.measurable_ofReal.comp_aemeasurable (hreal.aemeasurable hKmeas))
    refine hae.congr (Filter.Eventually.of_forall (fun x => ?_))
    change ENNReal.ofReal
        (chartAtlasPOU I M a (f x) * paramDensity (I := I) g f x) =
      ENNReal.ofReal (chartAtlasPOU I M a (f x)) *
        ENNReal.ofReal (paramDensity (I := I) g f x)
    rw [ENNReal.ofReal_mul ((chartAtlasPOU I M).nonneg a (f x))]
  let T : Set M := {a : M | (Function.support (chartAtlasPOU I M a)).Nonempty}
  have hT_count : T.Countable := countable_nonempty_support_of_pou (I := I) (chartAtlasPOU I M)
  let _ : Countable T := hT_count.to_subtype
  have hsupp : Function.support (fun a : M => ∫⁻ x in K,
      ENNReal.ofReal (chartAtlasPOU I M a (f x)) *
        ENNReal.ofReal (paramDensity (I := I) g f x) ∂(modelHaar (E := E))) ⊆ T := by
    intro a ha
    by_contra haT
    refine ha ?_
    have hzero : Function.support (chartAtlasPOU I M a) = ∅ := by
      change ¬ (Function.support (chartAtlasPOU I M a)).Nonempty at haT
      exact Set.not_nonempty_iff_eq_empty.mp haT
    have hpou_zero : ∀ x : E, chartAtlasPOU I M a (f x) = 0 := by
      intro x
      by_contra hne
      have : f x ∈ Function.support (chartAtlasPOU I M a) := hne
      rw [hzero] at this
      exact this
    simp only [hpou_zero, ENNReal.ofReal_zero, zero_mul, lintegral_zero]
  have hsupp_pou : ∀ x : E, Function.support (fun a : M =>
      ENNReal.ofReal (chartAtlasPOU I M a (f x))) ⊆ T := by
    intro x a ha
    refine Set.nonempty_iff_ne_empty.mpr ?_
    intro hempty
    have hzero : chartAtlasPOU I M a (f x) = 0 := by
      by_contra hne
      have : f x ∈ Function.support (chartAtlasPOU I M a) := hne
      rw [hempty] at this
      exact this
    simp only [Function.mem_support, ne_eq, hzero, ENNReal.ofReal_zero,
      not_true_eq_false] at ha
  rw [tsum_subtype_eq_of_support_subset hsupp,
    ← lintegral_tsum (fun a : T => hsm a.val)]
  refine lintegral_congr (fun x => ?_)
  rw [ENNReal.tsum_mul_right]
  have hone : (∑' a : T, ENNReal.ofReal (chartAtlasPOU I M a.val (f x))) = 1 := by
    rw [← tsum_subtype_eq_of_support_subset (hsupp_pou x)]
    exact tsum_ofReal_pou_eq_one (I := I) (chartAtlasPOU I M) (f x)
  rw [hone, one_mul]

theorem riemannianVolumeMeasure_image_le
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hKmeas : MeasurableSet K) (hKU : K ⊆ U)
    (hf : ContMDiffOn (modelWithCornersSelf ℝ E) I 1 f U)
    (himg : MeasurableSet (f '' K)) :
    riemannianVolumeMeasure (I := I) (M := M) g (f '' K) ≤
      ∫⁻ x in K, ENNReal.ofReal (paramDensity (I := I) g f x)
        ∂(modelHaar (E := E)) := by
  rw [riemannianVolumeMeasure_def, riemannianMeasure_def, Measure.sum_apply _ himg]
  exact (ENNReal.tsum_le_tsum (fun a =>
    (pou_term_map (I := I) g hU hKmeas hKU hf himg a).1)).trans_eq
      (tsum_setLIntegral_paramDensity (I := I) g hU hKmeas hKU hf)

theorem riemannianVolumeMeasure_image_le_of_isCompact
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U) :
    riemannianVolumeMeasure (I := I) (M := M) g (f '' K) ≤
      ∫⁻ x in K, ENNReal.ofReal (paramDensity (I := I) g f x)
        ∂(modelHaar (E := E)) := by
  exact riemannianVolumeMeasure_image_le (I := I) g hU hK.measurableSet hKU hf
    (hK.image_of_continuousOn (hf.continuousOn.mono hKU)).measurableSet

theorem riemannianVolumeMeasure_image_eq
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hK : MeasurableSet K) (hKU : K ⊆ U)
    (hf : ContMDiffOn (modelWithCornersSelf ℝ E) I 1 f U)
    (hinj : Set.InjOn f K) :
    riemannianVolumeMeasure (I := I) (M := M) g (f '' K) =
      ∫⁻ x in K, ENNReal.ofReal (paramDensity (I := I) g f x)
        ∂(modelHaar (E := E)) := by
  have himg : MeasurableSet (f '' K) :=
    hK.image_of_continuousOn_injOn (hf.continuousOn.mono hKU) hinj
  rw [riemannianVolumeMeasure_def, riemannianMeasure_def, Measure.sum_apply _ himg]
  exact (tsum_congr (fun a =>
    (pou_term_map (I := I) g hU hK hKU hf himg a).2 hinj)).trans
      (tsum_setLIntegral_paramDensity (I := I) g hU hK hKU hf)

end DifferentialGeometry.Integral.Measure
