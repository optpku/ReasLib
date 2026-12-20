/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.PartitionOfUnityChartKernel
import ReasLib.MeasureTheory.Function.LpSpace.SmoothLinearCombination
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.RightLimit
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder.CoefficientLimits
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.Representation.TensorReprFromFrame
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
lemma ae_eq_zero_off_of_tendsto_Lp
    {μ : Measure EuclN} {K : Set EuclN} {F : ℕ → Lp ℝ 2 μ} {glim : Lp ℝ 2 μ}
    (hF : ∀ n, ∀ᵐ y ∂μ, y ∉ K → (F n : EuclN → ℝ) y = 0)
    (h_tendsto : Filter.Tendsto F atTop (𝓝 glim)) :
    ∀ᵐ y ∂μ, y ∉ K → (glim : EuclN → ℝ) y = 0 := by
  classical
  have h_inMeasure : TendstoInMeasure μ (fun n => (F n : EuclN → ℝ)) atTop
      (glim : EuclN → ℝ) :=
    tendstoInMeasure_of_tendsto_Lp (p := 2) h_tendsto
  obtain ⟨ns, _hns_mono, h_ae⟩ := h_inMeasure.exists_seq_tendsto_ae
  have hF_sub : ∀ᵐ y ∂μ, ∀ i : ℕ, y ∉ K → (F (ns i) : EuclN → ℝ) y = 0 :=
    ae_all_iff.mpr (fun i => hF (ns i))
  filter_upwards [h_ae, hF_sub] with y h_lim h_zero hy
  have h_const : Filter.Tendsto (fun i => (F (ns i) : EuclN → ℝ) y) atTop (𝓝 0) := by
    refine Filter.Tendsto.congr (fun i => (h_zero i hy).symm) tendsto_const_nhds
  exact tendsto_nhds_unique h_lim h_const

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem eLpNorm_chartPulledWeighted_le_of_ae_zero_off_chartCutoffSupport_uniform
    {ι : Type*} (g : SmoothRiemannianMetric I M) (α : M) {f : ι → EuclN → ℝ}
    (hf : ∀ i, f i =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartCutoffSupport (I := I) (M := M) α)] (fun _ : EuclN => (0 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : ι,
        eLpNorm (f i) 2
            ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α))
          ≤ ENNReal.ofReal C *
            eLpNorm (f i) 2
              ((volume : Measure EuclN).restrict
                (chartTargetEuclid (I := I) (M := M) α)) := by
  obtain ⟨C, hC, h⟩ := eLpNorm_euclideanChartMeasure_le_of_ae_zero_off (F := ℝ)
    g α (chartCutoffSupport_isCompact (I := I) α)
    (chartCutoffSupport_subset_target (I := I) α) 2
  refine ⟨C, hC.le, fun i => h (f i) ?_⟩
  exact (ae_restrict_sdiff_iff (chartCutoffSupport_measurableSet (I := I) α)).mp (hf i)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[deprecated_arg hK_meas _hK_meas (since := "2026-12-15")]
theorem memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact
    (g : SmoothRiemannianMetric I M) (α : M) {w : EuclN → ℝ}
    {K : Set EuclN} (hK_compact : IsCompact K) (_hK_meas : MeasurableSet K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hwK : ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
      y ∉ K → w y = 0)
    (hw : MemLp w 2 ((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α))) :
    MemLp w 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
      (chartTargetEuclid (I := I) (M := M) α)) := by
  exact (memLp_euclideanChartMeasure_iff_of_ae_zero_off g α hK_compact hK_in hwK).mpr hw

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tensorL2ChartComponent_ae_zero_off_chartCutoffSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
      y ∉ chartCutoffSupport (I := I) (M := M) α →
        (tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ :
          EuclN → ℝ) y = 0 := by
  classical
  have h_dense : DenseRange
      (fun S : SmoothCcTensor g r s => (S : TensorL2 r s g)) := by
    have h := UniformSpace.Completion.denseRange_coe
      (α := SmoothCcTensor g r s)
    exact h
  have h_mem : u ∈ closure (Set.range
      (fun S : SmoothCcTensor g r s => (S : TensorL2 r s g))) := h_dense u
  obtain ⟨x, hx_range, hx_tendsto⟩ :=
    mem_closure_iff_seq_limit.mp h_mem
  choose S hS using hx_range
  have h_comp_tendsto : Filter.Tendsto
      (fun n => tensorL2ChartComponent (I := I) (M := M) g r s
        ((S n : TensorL2 r s g)) α P₀)
      atTop
      (𝓝 (tensorL2ChartComponent (I := I) (M := M) g r s u α P₀)) := by
    have h_clm := ((continuous_tensorL2ChartComponent (I := I) (M := M)
      g r s α P₀).tendsto u).comp hx_tendsto
    refine Filter.Tendsto.congr (fun n => ?_) h_clm
    simp only [Function.comp_apply, hS n]
  have h_term : ∀ n : ℕ,
      ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
        y ∉ chartCutoffSupport (I := I) (M := M) α →
          (tensorL2ChartComponent (I := I) (M := M) g r s
            ((S n : TensorL2 r s g)) α P₀ : EuclN → ℝ) y = 0 := by
    intro n
    have h_ae := tensorL2ChartComponent_smoothToTensorL2_coeFn
      (I := I) (M := M) g r s (S n) α P₀
    filter_upwards [h_ae] with y hy hyK
    rw [hy]
    exact tensorChartComponent_eq_zero_off_chartCutoffSupport
      (I := I) (M := M) g r s (S n) α P₀.1 P₀.2 hyK
  exact ae_eq_zero_off_of_tendsto_Lp h_term h_comp_tendsto

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorL2ChartComponent_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    MemLp (fun y => (tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ :
        EuclN → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_plain : MemLp (fun y => (tensorL2ChartComponent (I := I) (M := M)
      g r s u α P₀ : EuclN → ℝ) y) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    Lp.memLp (tensorL2ChartComponent (I := I) (M := M) g r s u α P₀)
  exact memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact
    (I := I) (M := M) g α
    (chartCutoffSupport_isCompact (I := I) (M := M) α)
    (chartCutoffSupport_measurableSet (I := I) (M := M) α)
    (chartCutoffSupport_subset_target (I := I) (M := M) α)
    (tensorL2ChartComponent_ae_zero_off_chartCutoffSupport
      (I := I) (M := M) g r s u α P₀)
    h_plain

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tensorL2ChartComponentCutoff_ae_zero_off_cutoffChartKernelEuclid
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
      y ∉ cutoffChartKernelEuclid (I := I) (M := M) α →
        (tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀ :
          EuclN → ℝ) y = 0 := by
  classical
  have h_dense : DenseRange
      (fun S : SmoothCcTensor g r s => (S : TensorL2 r s g)) :=
    UniformSpace.Completion.denseRange_coe (α := SmoothCcTensor g r s)
  obtain ⟨x, hx_range, hx_tendsto⟩ :=
    mem_closure_iff_seq_limit.mp (h_dense u)
  choose S hS using hx_range
  have h_comp_tendsto : Filter.Tendsto
      (fun n => tensorL2ChartComponentCutoff (I := I) (M := M) g r s
        ((S n : TensorL2 r s g)) α P₀)
      atTop
      (𝓝 (tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀)) := by
    have h_clm :=
      ((tensorL2ChartComponentCutoffCLM (I := I) (M := M) g r s α
        P₀).continuous.tendsto u).comp hx_tendsto
    refine Filter.Tendsto.congr (fun n => ?_) h_clm
    simp only [Function.comp_apply, hS n, tensorL2ChartComponentCutoffCLM_apply]
  have h_term : ∀ n : ℕ,
      ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
        y ∉ cutoffChartKernelEuclid (I := I) (M := M) α →
          (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
            ((S n : TensorL2 r s g)) α P₀ : EuclN → ℝ) y = 0 := by
    intro n
    have h_ae := tensorL2ChartComponentCutoff_smoothToTensorL2_coeFn
      (I := I) (M := M) g r s (S n) α P₀
    filter_upwards [h_ae] with y hy hyK
    rw [hy]
    exact cutoffComponentEuclid_eq_zero_off_cutoffChartKernelEuclid
      (I := I) (M := M) g r s (S n) α P₀.1 P₀.2 hyK
  exact ae_eq_zero_off_of_tendsto_Lp h_term h_comp_tendsto

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorL2ChartComponentCutoff_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    MemLp (fun y => (tensorL2ChartComponentCutoff (I := I) (M := M)
        g r s u α P₀ : EuclN → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_plain : MemLp (fun y => (tensorL2ChartComponentCutoff (I := I) (M := M)
      g r s u α P₀ : EuclN → ℝ) y) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    Lp.memLp (tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀)
  exact memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact
    (I := I) (M := M) g α
    (cutoffChartKernelEuclid_isCompact (I := I) (M := M) α)
    (cutoffChartKernelEuclid_measurableSet (I := I) (M := M) α)
    (cutoffChartKernelEuclid_subset_chartTargetEuclid (I := I) (M := M) α)
    (tensorL2ChartComponentCutoff_ae_zero_off_cutoffChartKernelEuclid
      (I := I) (M := M) g r s u α P₀)
    h_plain

omit [CompleteSpace E] in
theorem crossLeftLimitComponent_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : TensorCompIdx (E := E) r (s + 1)) :
    MemLp (fun y => (crossLeftLimitComponent (I := I) (M := M)
        g r s i α P : EuclN → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  rw [crossLeftLimitComponent]
  exact tensorL2ChartComponentCutoff_memLp_weighted (I := I) (M := M)
    g r (s + 1)
    (tensorCovGradL2Compl (I := I) (M := M) g r s
      (eigenvectorResolvent (I := I) (M := M) g r s i))
    α P

omit [CompleteSpace E] in
theorem crossRightLimitComponent_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : TensorCompIdx (E := E) r s) :
    MemLp (fun y => (crossRightLimitComponent (I := I) (M := M)
        g r s i α P : EuclN → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  rw [crossRightLimitComponent]
  exact tensorL2ChartComponentCutoff_memLp_weighted (I := I) (M := M) g r s
    (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
      (eigenvectorResolvent (I := I) (M := M) g r s i))
    α P

omit [CompleteSpace E] in
lemma covPrincipalRotationCoeffLimit_eq_zero_off_chartCutoffSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    {y : EuclN} (hy : y ∉ chartCutoffSupport (I := I) (M := M) α) :
    covPrincipalRotationCoeffLimit (I := I) (M := M)
        g r s i α P₀ y = 0 := by
  classical
  rw [covPrincipalRotationCoeffLimit]
  refine Finset.sum_eq_zero (fun P _ => Finset.sum_eq_zero (fun Q _ =>
    Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun l _ => ?_))))
  rw [Set.indicator_of_notMem hy, zero_mul]

omit [CompleteSpace E] in
lemma covLowerOrderRotationValueCoeffLimit_eq_zero_off_chartCutoffSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    {y : EuclN} (hy : y ∉ chartCutoffSupport (I := I) (M := M) α) :
    covLowerOrderRotationValueCoeffLimit (I := I) (M := M)
        g r s i α P₀ y = 0 := by
  classical
  rw [covLowerOrderRotationValueCoeffLimit,
    Finset.sum_eq_zero (fun P _ => Finset.sum_eq_zero (fun Q _ =>
      Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun l _ => by
        rw [Set.indicator_of_notMem hy, zero_mul])))),
    Finset.sum_eq_zero (fun P _ => Finset.sum_eq_zero (fun Q _ =>
      Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun l _ =>
        Finset.sum_eq_zero (fun p _ => by
          rw [Set.indicator_of_notMem hy, zero_mul]))))),
    add_zero]

omit [CompleteSpace E] in
lemma weightedGradCoeffDivLimit_eq_zero_off_chartCutoffSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (l : Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∉ chartCutoffSupport (I := I) (M := M) α) :
    weightedGradCoeffDivLimit (I := I) (M := M)
        g r s i α P₀ l y = 0 := by
  classical
  rw [weightedGradCoeffDivLimit,
    Finset.sum_eq_zero (fun P _ => Finset.sum_eq_zero (fun Q _ =>
      Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun p _ => by
        rw [Set.indicator_of_notMem hy, zero_mul])))),
    Finset.sum_eq_zero (fun P _ => Finset.sum_eq_zero (fun Q _ =>
      Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun p _ => by
        rw [Set.indicator_of_notMem hy, zero_mul])))),
    add_zero]

omit [CompleteSpace E] in
theorem covPrincipalRotationCoeffLimit_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    MemLp (covPrincipalRotationCoeffLimit (I := I) (M := M)
        g r s i α P₀) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_plain : MemLp (covPrincipalRotationCoeffLimit (I := I) (M := M)
      g r s i α P₀) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    covPrincipalRotationCoeffLimit_memLp (I := I) (M := M)
      g r s i α P₀
  exact memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact
    (I := I) (M := M) g α
    (chartCutoffSupport_isCompact (I := I) (M := M) α)
    (chartCutoffSupport_measurableSet (I := I) (M := M) α)
    (chartCutoffSupport_subset_target (I := I) (M := M) α)
    (Filter.Eventually.of_forall (fun y hy =>
      covPrincipalRotationCoeffLimit_eq_zero_off_chartCutoffSupport
        (I := I) (M := M) g r s i α P₀ hy))
    h_plain

omit [CompleteSpace E] in
theorem covLowerOrderRotationValueCoeffLimit_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    MemLp (covLowerOrderRotationValueCoeffLimit (I := I) (M := M)
        g r s i α P₀) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_plain : MemLp (covLowerOrderRotationValueCoeffLimit
      (I := I) (M := M) g r s i α P₀) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    covLowerOrderRotationValueCoeffLimit_memLp (I := I) (M := M)
      g r s i α P₀
  exact memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact
    (I := I) (M := M) g α
    (chartCutoffSupport_isCompact (I := I) (M := M) α)
    (chartCutoffSupport_measurableSet (I := I) (M := M) α)
    (chartCutoffSupport_subset_target (I := I) (M := M) α)
    (Filter.Eventually.of_forall (fun y hy =>
      covLowerOrderRotationValueCoeffLimit_eq_zero_off_chartCutoffSupport
        (I := I) (M := M) g r s i α P₀ hy))
    h_plain

omit [CompleteSpace E] in
theorem weightedGradCoeffDivLimit_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (l : Fin (Module.finrank ℝ E)) :
    MemLp (weightedGradCoeffDivLimit (I := I) (M := M)
        g r s i α P₀ l) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_plain : MemLp (weightedGradCoeffDivLimit (I := I) (M := M)
      g r s i α P₀ l) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    weightedGradCoeffDivLimit_memLp (I := I) (M := M)
      g r s i α P₀ l
  exact memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact
    (I := I) (M := M) g α
    (chartCutoffSupport_isCompact (I := I) (M := M) α)
    (chartCutoffSupport_measurableSet (I := I) (M := M) α)
    (chartCutoffSupport_subset_target (I := I) (M := M) α)
    (Filter.Eventually.of_forall (fun y hy =>
      weightedGradCoeffDivLimit_eq_zero_off_chartCutoffSupport
        (I := I) (M := M) g r s i α P₀ l hy))
    h_plain

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem memLp_weighted_contDiffOn_mul
    (g : SmoothRiemannianMetric I M) (α : M)
    {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α))
    {K : Set EuclN} (hK_compact : IsCompact K) (hK_meas : MeasurableSet K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    {w : EuclN → ℝ}
    (hw : MemLp w 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)))
    (hw_zero : ∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
      y ∉ K → w y = 0) :
    MemLp (fun y => c y * w y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  exact hw.continuousOn_mul_of_ae_zero_off (hc.continuousOn.mono hK_in)
    hK_compact hK_meas hw_zero

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma chartPulledWeightedMeasure_restrict_absolutelyContinuous
    (g : SmoothRiemannianMetric I M) (α : M) :
    (chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α) ≪
      (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α) := by
  unfold chartPulledWeightedMeasure
  exact (withDensity_absolutelyContinuous (volume : Measure EuclN) _).restrict _

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tensorL2ChartComponent_ae_zero_off_chartCutoffSupport_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    ∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
      y ∉ chartCutoffSupport (I := I) (M := M) α →
        (tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ :
          EuclN → ℝ) y = 0 :=
  (chartPulledWeightedMeasure_restrict_absolutelyContinuous (I := I) (M := M)
    g α).ae_le
    (tensorL2ChartComponent_ae_zero_off_chartCutoffSupport
      (I := I) (M := M) g r s u α P₀)

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tensorL2ChartComponentCutoff_ae_zero_off_cutoffChartKernelEuclid_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    ∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
      y ∉ cutoffChartKernelEuclid (I := I) (M := M) α →
        (tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀ :
          EuclN → ℝ) y = 0 :=
  (chartPulledWeightedMeasure_restrict_absolutelyContinuous (I := I) (M := M)
    g α).ae_le
    (tensorL2ChartComponentCutoff_ae_zero_off_cutoffChartKernelEuclid
      (I := I) (M := M) g r s u α P₀)

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
lemma componentLpLimit_ae_zero_off_chartCutoffSupport_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : TensorCompIdx (E := E) r s) :
    ∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
      y ∉ chartCutoffSupport (I := I) (M := M) α →
        ((componentLpLimit (I := I) (M := M) g r s i α P :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y = 0 := by
  classical
  set uVec :=
    tensorResolventEigenbasisVec (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i
    with huVec_def
  have h_smul_w : (fun y => ((componentLpLimit (I := I) (M := M)
        g r s i α P :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      =ᵐ[(chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      (fun y => i.fst.val •
        ((tensorL2ChartComponent (I := I) (M := M) g r s uVec α P :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) :=
    (chartPulledWeightedMeasure_restrict_absolutelyContinuous (I := I) (M := M)
      g α).ae_le
      (by rw [componentLpLimit]; exact Lp.coeFn_smul i.fst.val _)
  have h_comp_zero := tensorL2ChartComponent_ae_zero_off_chartCutoffSupport_weighted
    (I := I) (M := M) g r s uVec α P
  filter_upwards [h_smul_w, h_comp_zero] with y hy hy_zero hyK
  rw [hy, smul_eq_mul, hy_zero hyK, mul_zero]

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
lemma componentLpLimit_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : TensorCompIdx (E := E) r s) :
    MemLp (fun y => ((componentLpLimit (I := I) (M := M)
        g r s i α P :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  set uVec :=
    tensorResolventEigenbasisVec (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i
    with huVec_def
  have h_comp : MemLp (fun y => (tensorL2ChartComponent (I := I) (M := M)
      g r s uVec α P : EuclN → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    tensorL2ChartComponent_memLp_weighted (I := I) (M := M) g r s uVec α P
  have h_smul : (fun y => ((componentLpLimit (I := I) (M := M)
        g r s i α P :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      =ᵐ[(chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      (fun y => i.fst.val •
        ((tensorL2ChartComponent (I := I) (M := M) g r s uVec α P :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) :=
    (chartPulledWeightedMeasure_restrict_absolutelyContinuous (I := I) (M := M)
      g α).ae_le
      (by rw [componentLpLimit]; exact Lp.coeFn_smul i.fst.val _)
  exact (h_comp.const_smul i.fst.val).ae_eq h_smul.symm

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
