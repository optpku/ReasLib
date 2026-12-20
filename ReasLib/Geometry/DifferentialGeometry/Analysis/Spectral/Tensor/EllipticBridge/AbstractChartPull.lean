/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.LpSpace.SmoothLinearCombination
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Component.PartitionOfUnityBridge
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Completion
open DifferentialGeometry.TensorMetric
  (tensorInnerPointwise
    tensorInnerPointwise_zero_left)
open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma wrappedComponentProj_section_eq_tensorChartComponentRaw
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M) (b : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    wrappedComponentProj (I := I) (M := M) r s α b Idx Jdx (S.toSection b) =
      tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx b := by
  rw [wrappedComponentProj_apply, tensorChartComponentRaw_def]
  rfl

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorInnerPointwise_chart_eq_component_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Sg T : SmoothCcTensor g r s) (α : M)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorInnerPointwise (I := I) (M := M) g r s
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (Sg.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        (T.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      ∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
        covChartMetricGram (I := I) (M := M) g r s α P Q y *
          tensorComponentEuclid (I := I) (M := M) g r s Sg α P y *
          tensorComponentEuclid (I := I) (M := M) g r s T α Q y := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hb_chart : b ∈ (chartAt H α).source :=
    symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  rw [show Sg.toFun b = TensorRSSpace.toModel (Sg.toSection b) from rfl]
  rw [show T.toFun b = TensorRSSpace.toModel (T.toSection b) from rfl]
  rw [tensorInnerPointwise_toModel_eq_component_sum (I := I) (M := M)
    g r s α hb_chart (Sg.toSection b) (T.toSection b)]
  refine Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl (fun Q _ => ?_))
  rw [show chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
        (tensorChartBasisElement (E := E) r s P.1 P.2)
        (tensorChartBasisElement (E := E) r s Q.1 Q.2) =
      covChartMetricGram (I := I) (M := M) g r s α P Q y from by
    rw [covChartMetricGram_def, ← hb_def]]
  rw [wrappedComponentProj_section_eq_tensorChartComponentRaw
    (I := I) (M := M) g r s Sg α b P.1 P.2,
    wrappedComponentProj_section_eq_tensorChartComponentRaw
      (I := I) (M := M) g r s T α b Q.1 Q.2]
  rw [show tensorChartComponentRaw (I := I) (M := M) g r s Sg α P.1 P.2 b =
      tensorComponentEuclid (I := I) (M := M) g r s Sg α P y from by
    rw [tensorComponentEuclid_apply_of_mem (I := I) (M := M) g r s Sg α P hy,
      hb_def]]
  rw [show tensorChartComponentRaw (I := I) (M := M) g r s T α Q.1 Q.2 b =
      tensorComponentEuclid (I := I) (M := M) g r s T α Q y from by
    rw [tensorComponentEuclid_apply_of_mem (I := I) (M := M) g r s T α Q hy,
      hb_def]]
  ring

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma pairingIntegrand_continuous
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Sg T : SmoothCcTensor g r s) :
    Continuous
      (fun x : M => tensorInnerPointwise (I := I) (M := M) g r s x
        (Sg.toFun x) (T.toFun x)) :=
  DifferentialGeometry.Integral.L2.SmoothCcTensor.continuous_inner_cross
    (I := I) (M := M) Sg T

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma pairingIntegrand_tsupport_subset
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Sg T : SmoothCcTensor g r s) (α : M)
    (hSg : tsupport Sg.toFun ⊆ (chartAt H α).source) :
    tsupport
        (fun x : M => tensorInnerPointwise (I := I) (M := M) g r s x
          (Sg.toFun x) (T.toFun x)) ⊆
      (chartAt H α).source := by
  refine (closure_minimal ?_ (isClosed_tsupport Sg.toFun)).trans hSg
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hx_notsupp
  exact hx (by
    rw [image_eq_zero_of_notMem_tsupport hx_notsupp]
    exact tensorInnerPointwise_zero_left (I := I) (M := M) g r s x (T.toFun x))

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorL2Inner_chartSupported_chart_pull
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Sg T : SmoothCcTensor g r s) (α : M)
    (hSg : tsupport Sg.toFun ⊆ (chartAt H α).source) :
    tensorL2Inner (I := I) (M := M) g r s Sg.toFun T.toFun =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          (∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
            covChartMetricGram (I := I) (M := M) g r s α P Q y *
              tensorComponentEuclid (I := I) (M := M) g r s Sg α P y *
              tensorComponentEuclid (I := I) (M := M) g r s T α Q y)
        ∂(volume : Measure EuclN) := by
  classical
  rw [show tensorL2Inner (I := I) (M := M) g r s Sg.toFun T.toFun =
      ∫ x, tensorInnerPointwise (I := I) (M := M) g r s x (Sg.toFun x) (T.toFun x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) from rfl]
  have hcont : Continuous
      (fun x : M => tensorInnerPointwise (I := I) (M := M) g r s x
        (Sg.toFun x) (T.toFun x)) :=
    pairingIntegrand_continuous (I := I) (M := M) g r s Sg T
  have hsupp : tsupport
      (fun x : M => tensorInnerPointwise (I := I) (M := M) g r s x
        (Sg.toFun x) (T.toFun x)) ⊆
      (chartAt H α).source :=
    pairingIntegrand_tsupport_subset (I := I) (M := M) g r s Sg T α hSg
  rw [integral_riemannianVolumeMeasure_eq_euclidean_chartTarget
    (I := I) (M := M) g α hcont hsupp]
  rw [map_toEuclidean_modelHaar_eq_volume (E := E)]
  have hctE_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_measurableSet
      (I := I) (M := M) α
  refine setIntegral_congr_fun hctE_meas (fun y hy => ?_)
  rw [tensorInnerPointwise_chart_eq_component_sum (I := I) (M := M)
    g r s Sg T α hy]

private noncomputable def chartPullCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Sg : SmoothCcTensor g r s) (Q : CompIdx E r s) : EuclN → ℝ :=
  fun y => ∑ P : CompIdx E r s,
    densityOnEuclid (I := I) g α y *
      covChartMetricGram (I := I) (M := M) g r s α P Q y *
      tensorComponentEuclid (I := I) (M := M) g r s Sg α P y

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
private lemma chartPullCoeff_memLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Sg : SmoothCcTensor g r s) (Q : CompIdx E r s)
    (hSg : tsupport Sg.toFun ⊆ (chartAt H α).source) :
    MemLp (chartPullCoeff (I := I) (M := M) g r s α Sg Q) 2
      (chartLebesgueMeasure (I := I) (M := M) α) := by
  classical
  unfold chartPullCoeff
  refine memLp_finsetSum _ fun P _ => ?_
  let v := tensorComponentEuclid g r s Sg α P
  have hk : IsCompact (tsupport v) := tensorComponentEuclid_hasCompactSupport g r s Sg α P hSg
  have hv : MemLp v 2 (chartLebesgueMeasure (I := I) α) :=
    (tensorComponentEuclid_contDiff g r s Sg α P hSg).continuous.memLp_of_hasCompactSupport hk
  exact hv.continuousOn_mul_of_ae_zero_off
    (((densityOnEuclid_contDiffOn (I := I) g α).continuousOn.mul
      (covChartMetricGram_contDiffOn g r s α P Q).continuousOn).mono
        (tensorComponentEuclid_tsupport_subset g r s Sg α P hSg))
    hk hk.measurableSet (.of_forall fun _ hy => image_eq_zero_of_notMem_tsupport hy)

private noncomputable def chartPullCoeffLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Sg : SmoothCcTensor g r s) (Q : CompIdx E r s)
    (hSg : tsupport Sg.toFun ⊆ (chartAt H α).source) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  (chartPullCoeff_memLp (I := I) (M := M) g r s α Sg Q hSg).toLp _

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
private lemma inner_chartPullCoeffLp_eq_integral
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Sg : SmoothCcTensor g r s) (Q : CompIdx E r s)
    (hSg : tsupport Sg.toFun ⊆ (chartAt H α).source)
    (w : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    (⟪chartPullCoeffLp (I := I) (M := M) g r s α Sg Q hSg, w⟫_ℝ : ℝ) =
      ∫ y, chartPullCoeff (I := I) (M := M) g r s α Sg Q y * (w : EuclN → ℝ) y
        ∂(chartLebesgueMeasure (I := I) (M := M) α) := by
  classical
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  have hcoe : ((chartPullCoeffLp (I := I) (M := M) g r s α Sg Q hSg :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
      chartPullCoeff (I := I) (M := M) g r s α Sg Q := by
    unfold chartPullCoeffLp
    exact MemLp.coeFn_toLp _
  filter_upwards [hcoe] with y hy
  rw [RCLike.inner_apply, conj_trivial, hy, mul_comm]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
/-- Write the chart integral as a finite sum of L² pairings. The coefficient
depends only on the test tensor, so it works with any family of L² components. -/
private lemma chartPull_integral_eq_sum_inner
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (S : SmoothCcTensor g r s)
    (hs : tsupport S.toFun ⊆ (chartAt H α).source)
    (U : CompIdx E r s → Lp ℝ 2 (chartLebesgueMeasure (I := I) α)) :
    (∫ y in chartTargetEuclid (I := I) α, densityOnEuclid (I := I) g α y *
      (∑ P : CompIdx E r s, ∑ Q : CompIdx E r s, covChartMetricGram g r s α P Q y *
        tensorComponentEuclid g r s S α P y * U Q y) ∂(volume : Measure EuclN)) =
      ∑ Q, ⟪chartPullCoeffLp g r s α S Q hs, U Q⟫_ℝ := by
  classical
  have he (y : EuclN) : densityOnEuclid (I := I) g α y *
      (∑ P : CompIdx E r s, ∑ Q : CompIdx E r s, covChartMetricGram g r s α P Q y *
        tensorComponentEuclid g r s S α P y * U Q y) =
      ∑ Q, chartPullCoeff g r s α S Q y * U Q y := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Finset.mul_sum, chartPullCoeff, Finset.sum_mul]
    exact Finset.sum_congr rfl fun P _ => by simp only [mul_assoc]
  simp_rw [he]
  erw [integral_finsetSum _ fun Q _ =>
    (chartPullCoeff_memLp g r s α S Q hs).integrable_mul (Lp.memLp (U Q))]
  exact Finset.sum_congr rfl fun Q _ => (inner_chartPullCoeffLp_eq_integral g r s α S Q hs (U Q)).symm

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
/-- Transfer a localization from a smooth test tensor to the L² argument.
The identity of components is pointwise, while the result on the completion
is independent of the chosen representatives. -/
theorem tensorL2Inner_localized_chart_pull
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ (chartAt H α).source)
    (u : TensorL2 r s g) (S T : SmoothCcTensor g r s)
    (hs : tsupport S.toFun ⊆ (chartAt H α).source)
    (ht : tsupport T.toFun ⊆ (chartAt H α).source)
    (h : ∀ P : CompIdx E r s, tensorComponentEuclid g r s T α P =
      localizedTensorChartComponent g r s α χ P.1 P.2 S) :
    ⟪(T : TensorL2 r s g), u⟫_ℝ =
      ∫ y in chartTargetEuclid (I := I) α, densityOnEuclid (I := I) g α y *
        (∑ P : CompIdx E r s, ∑ Q : CompIdx E r s, covChartMetricGram g r s α P Q y *
          tensorComponentEuclid g r s S α P y *
            localizedTensorL2ChartComponentCLM g r s α χ hχ Q u y)
        ∂(volume : Measure EuclN) := by
  classical
  let F := localizedTensorL2ChartComponentCLM g r s α χ hχ
  let A := fun z : TensorL2 r s g =>
    ∑ Q, ⟪chartPullCoeffLp g r s α S Q hs, F Q z⟫_ℝ
  have hc : Continuous A :=
    continuous_finsetSum _ fun Q _ => continuous_const.inner (F Q).continuous
  rw [chartPull_integral_eq_sum_inner g r s α S hs (fun Q => F Q u)]
  suffices heq : (fun z : TensorL2 r s g => ⟪(T : TensorL2 r s g), z⟫_ℝ) = A from
    congrFun heq u
  apply (denseRange_smoothToTensorL2 g r s).equalizer (continuous_const.inner continuous_id) hc
  funext V
  change ⟪(T : TensorL2 r s g), (V : TensorL2 r s g)⟫_ℝ =
    ∑ Q, ⟪chartPullCoeffLp g r s α S Q hs, F Q (V : TensorL2 r s g)⟫_ℝ
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def,
    tensorL2Inner_chartSupported_chart_pull g r s T V α ht,
    ← chartPull_integral_eq_sum_inner g r s α S hs (fun Q => F Q (V : TensorL2 r s g))]
  have he : ∀ᵐ y ∂chartLebesgueMeasure (I := I) α, ∀ Q : CompIdx E r s,
      F Q (V : TensorL2 r s g) y = localizedTensorChartComponent g r s α χ Q.1 Q.2 V y := by
    refine ae_all_iff.mpr fun Q => ?_
    unfold F
    rw [localizedTensorL2ChartComponentCLM_coe]
    exact MemLp.coeFn_toLp _
  apply integral_congr_ae
  filter_upwards [he] with y hy
  apply congrArg (densityOnEuclid (I := I) g α y * ·)
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  rw [h P, hy Q, localizedTensorChartComponent_apply, localizedTensorChartComponent_apply,
    tensorComponentEuclid_def, tensorComponentEuclid_def]
  dsimp only
  ring

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorL2Inner_pouSmul_tensorL2ChartComponent_pull
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (u : TensorL2 r s g) (Sg : SmoothCcTensor g r s)
    (hSg : tsupport Sg.toFun ⊆ (chartAt H α).source) :
    (⟪(pouSmul (I := I) (M := M) g r s α Sg : TensorL2 r s g), u⟫_ℝ : ℝ) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          (∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
            covChartMetricGram (I := I) (M := M) g r s α P Q y *
              tensorComponentEuclid (I := I) (M := M) g r s Sg α P y *
              ((tensorL2ChartComponent (I := I) (M := M) g r s u α Q :
                  Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
        ∂(volume : Measure EuclN) := by
  exact tensorL2Inner_localized_chart_pull g r s α (chartAtlasPOU I M α)
    (chartAtlasPOU_isSubordinate (I := I) (M := M) α) u Sg (pouSmul g r s α Sg) hSg
    (pouSmul_tsupport_subset_chartSource g r s α Sg)
    (fun P => (tensorChartComponent_eq_tensorComponentEuclid_pouSmul g r s α Sg P).symm)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
