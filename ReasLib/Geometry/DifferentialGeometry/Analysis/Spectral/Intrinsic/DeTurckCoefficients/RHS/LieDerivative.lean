/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.ChartSlope
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.ChartExpansion
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.Coefficient
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.SmoothFamily
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.ChartLieDerivative

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
  (extChartAt_target_subset_interior_of_boundaryless)
open DifferentialGeometry.PDE.DeTurck (deTurckVF)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.PDE.DeTurck.DeTurckLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance instCompleteSpaceE_tame : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

private noncomputable def realizedDeTurckLiePathValue
    (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (v w : TangentSpace I x) (s : ℝ) : ℝ :=
  lieDerivMetricClm (I := I)
    (DifferentialGeometry.PDE.DeTurck.RicciLinearization.realizedMetricPath
      (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      (le_max_left 0 (min s 1))
      (max_le zero_le_one (min_le_right s 1)))
    (deTurckVF (I := I)
      (smoothRiemannianMetricToInfty (I := I)
        (DifferentialGeometry.PDE.DeTurck.RicciLinearization.realizedMetricPath
          (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
          (le_max_left 0 (min s 1))
          (max_le zero_le_one (min_le_right s 1))))
      (smoothRiemannianMetricToInfty (I := I) g_bg)) x v w

noncomputable def linearizedDeTurckLieAt
    (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (v w : TangentSpace I x) (s₀ : ℝ) : ℝ :=
  deriv (realizedDeTurckLiePathValue (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w) s₀

noncomputable def realizedDeTurckLieChartSum
    (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (x : M) (v w : TangentSpace I x) (s : ℝ) : ℝ :=
  ∑ i, ∑ j,
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) x v)) i *
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) x w)) j *
      DeTurckCoefficients.chartLieDeTurckComp (I := I)
        (DifferentialGeometry.PDE.DeTurck.RicciLinearization.metricPerturbationPath
          (I := I) g₀ T T' hδ hδ' s) g_bg x i j (extChartAt I x x)

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem realizedDeTurckLieChartSum_contDiffAt
    (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ}
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (v w : TangentSpace I x) {s₀ : ℝ}
    (hs : s₀ ∈ metricPerturbationPathDomain δ δ') :
    ContDiffAt ℝ ∞ (realizedDeTurckLieChartSum (I := I) g₀ g_bg T T' hδ hδ' x v w) s₀ := by
  refine metricPerturbationPath_chartSum_contDiffAt g₀ T T' hδ hδ' x
    (fun i j =>
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) x v)) i *
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) x w)) j)
    (fun g => DeTurckCoefficients.chartLieDeTurckComp (I := I) g g_bg x) ?_
  exact fun hG i j hy => chartLieDeTurckComp_joint_contDiffAt (I := I) _ x hG g_bg i j hs hy

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem realizedDeTurckLiePathValue_eq_chartSum_on_Icc
    (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (v w : TangentSpace I x) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    realizedDeTurckLiePathValue (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w s =
      realizedDeTurckLieChartSum (I := I) g₀ g_bg T T' hδ hδ' x v w s := by
  have hxgood : x ∈ DifferentialGeometry.Geometry.Connection.chartLeviCivitaGoodSet (I := I) x :=
    DifferentialGeometry.Geometry.Connection.self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  rw [realizedDeTurckLiePathValue, realizedMetricPath_clamp_eq g₀ T T' hδ_lt hδ hδ'_lt hδ' hs,
    lieDerivMetricClm_apply, realizedDeTurckLieChartSum]
  rw [DifferentialGeometry.PDE.DeTurck.lieDerivMetric_apply]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp only [smoothRiemannianMetricToInfty]
  rw [DifferentialGeometry.PDE.DeTurck.lieDerivMetricMatrix_def_chart,
    DeTurckCoefficients.chartLieDerivMetricMatrix_deTurckVF_eq_chartLieDeTurckComp
      (I := I)
      (DifferentialGeometry.PDE.DeTurck.RicciLinearization.metricPerturbationPath
        (I := I) g₀ T T' hδ hδ' s) g_bg x i j hxgood]
  simp only [DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_repr]

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem realizedDeTurckLiePathValue_contDiffOn_Icc
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound g₀ (ccTensorBilinSymm g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound g₀ (ccTensorBilinSymm g₀ T') δ')
    (x : M) (v w : TangentSpace I x) :
    ContDiffOn ℝ ∞ (realizedDeTurckLiePathValue g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w) (Icc (0 : ℝ) 1) := by
  refine ContDiffOn.congr (f := realizedDeTurckLieChartSum g₀ g_bg T T' hδ hδ' x v w) ?_
    (fun _ hs => realizedDeTurckLiePathValue_eq_chartSum_on_Icc g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w hs)
  intro s hs
  exact (realizedDeTurckLieChartSum_contDiffAt g₀ g_bg T T' hδ hδ' x v w
    (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs)).contDiffWithinAt

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem linearizedDeTurckLieAt_eq_deriv_chartSum_on_Ioo
    (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (v w : TangentSpace I x) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    linearizedDeTurckLieAt (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w s =
      deriv (realizedDeTurckLieChartSum (I := I) g₀ g_bg T T' hδ hδ' x v w) s := by
  have heq : realizedDeTurckLiePathValue (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w
      =ᶠ[nhds s] realizedDeTurckLieChartSum (I := I) g₀ g_bg T T' hδ hδ' x v w := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact realizedDeTurckLiePathValue_eq_chartSum_on_Icc (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ'
      x v w (Set.mem_Icc_of_Ioo ht)
  rw [linearizedDeTurckLieAt]
  exact Filter.EventuallyEq.deriv_eq heq

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem linearizedDeTurckLieAt_intervalIntegrable
    (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (v w : TangentSpace I x) :
    IntervalIntegrable
      (linearizedDeTurckLieAt (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w)
      MeasureTheory.volume 0 1 := by
  exact (realizedDeTurckLiePathValue_contDiffOn_Icc g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w)
    |>.intervalIntegrable_of_eqOn_deriv (by simp) zero_le_one (fun _ _ => rfl)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem lieDerivMetricClm_realized_sub_eq_integral_linearizedDeTurckLie
    (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (v w : TangentSpace I x) :
    lieDerivMetricClm (I := I)
        (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ)
        (deTurckVF (I := I)
          (smoothRiemannianMetricToInfty (I := I)
            (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ))
          (smoothRiemannianMetricToInfty (I := I) g_bg)) x v w -
      lieDerivMetricClm (I := I)
        (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ')
        (deTurckVF (I := I)
          (smoothRiemannianMetricToInfty (I := I)
            (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ'))
          (smoothRiemannianMetricToInfty (I := I) g_bg)) x v w =
      ∫ s in (0 : ℝ)..1,
        linearizedDeTurckLieAt (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w s := by
  have hreg := realizedDeTurckLiePathValue_contDiffOn_Icc g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w
  have hint := hreg.integral_eq_sub_of_eqOn_deriv
    (d := linearizedDeTurckLieAt g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w)
    (by simp) zero_le_one (fun _ _ => rfl)
  rw [hint, realizedDeTurckLiePathValue, realizedDeTurckLiePathValue,
    realizedMetricPath_clamp_eq g₀ T T' hδ_lt hδ hδ'_lt hδ' (s := 1) ⟨zero_le_one, le_rfl⟩,
    realizedMetricPath_clamp_eq g₀ T T' hδ_lt hδ hδ'_lt hδ' (s := 0) ⟨le_rfl, zero_le_one⟩,
    metricPerturbationPath_one g₀ T T' hδ_lt hδ hδ'_lt hδ',
    metricPerturbationPath_zero g₀ T T' hδ_lt hδ hδ'_lt hδ']

open DifferentialGeometry.Geometry.Operator

namespace DeTurckCoefficients

omit [CompactSpace M] [SigmaCompactSpace M]
    [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem chartLie_symm
    (g g_bg : SmoothRiemannianMetric I M) (x : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartLieDeTurckComp (I := I) g g_bg x i j y =
      chartLieDeTurckComp (I := I) g g_bg x j i y := by
  have hA : (∑ k : Fin (Module.finrank ℝ E),
        chartDeTurckVFComp (I := I) g g_bg x k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g x i j) y) =
      ∑ k : Fin (Module.finrank ℝ E),
        chartDeTurckVFComp (I := I) g g_bg x k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g x j i) y := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    apply congrArg (fun f : E → ℝ => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k f y)
    funext z
    exact chartGramOnE_symm (I := I) g x i j z
  have hB : (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g x k j y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g g_bg x k) y) =
      ∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g x j k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g g_bg x k) y := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [chartGramOnE_symm (I := I) g x k j y]
  have hC : (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g x i k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g g_bg x k) y) =
      ∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g x k i y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g g_bg x k) y := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [chartGramOnE_symm (I := I) g x i k y]
  rw [chartLieDeTurckComp_def, chartLieDeTurckComp_def, hA, hB, hC]
  ring

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem lieSlope_symm
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (i j : Fin (Module.finrank ℝ E)) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    lieDeTurckChartSlope (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
        g_bg x i j s (extChartAt I x x) =
      lieDeTurckChartSlope (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
        g_bg x j i s (extChartAt I x x) := by
  rw [← deriv_metricPerturbationPath_chartLieDeTurckComp_eq_chartSlope (I := I)
      g₀ T T' hδ_lt hδ hδ'_lt hδ' g_bg x i j hs,
    ← deriv_metricPerturbationPath_chartLieDeTurckComp_eq_chartSlope (I := I)
      g₀ T T' hδ_lt hδ hδ'_lt hδ' g_bg x j i hs]
  congr 1
  funext t
  exact chartLie_symm (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t) g_bg x i j (extChartAt I x x)

end DeTurckCoefficients

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem hasDerivAt_realizedDeTurckLieChartSum
    (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (v w : TangentSpace I x) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (realizedDeTurckLieChartSum (I := I) g₀ g_bg T T' hδ hδ' x v w)
      (DeTurckCoefficients.lieSumSlope g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w s₀) s₀ := by
  have hmem : s₀ ∈ metricPerturbationPathDomain δ δ' :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt ⟨hs₀.1.le, hs₀.2.le⟩
  have hy : extChartAt I x x ∈ interior (extChartAt I x).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) x (mem_extChartAt_target x)
  unfold realizedDeTurckLieChartSum DeTurckCoefficients.lieSumSlope
  simp only [DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_repr,
    DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_apply]
  conv => arg 1; ext t; rw [Finset.sum_comm]
  refine HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => ?_))
  rw [DeTurckCoefficients.lieSlope_symm g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x i j hs₀]
  exact (DifferentialGeometry.PDE.DeTurck.RicciLinearization.hasDerivAt_metricPerturbationPath_chartLieDeTurckComp_chartSlope
    g₀ T T' hδ_lt hδ hδ'_lt hδ' g_bg x j i hy hmem).const_mul _

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DeTurckCoefficients

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem linearizedDeTurckLieAt_eq_lieSumSlope
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (v w : TangentSpace I x) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    linearizedDeTurckLieAt g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w s =
      lieSumSlope g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w s := by
  rw [linearizedDeTurckLieAt_eq_deriv_chartSum_on_Ioo g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w hs,
    (hasDerivAt_realizedDeTurckLieChartSum g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w hs).deriv]

omit [SigmaCompactSpace M] in
theorem linearizedDeTurckLieAt_eq_covariantJet
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (v w : TangentSpace I x) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    linearizedDeTurckLieAt (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w s =
      unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 2 2
              (deTurckLieCoeffField (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg +
                lieCorrectionZeroField (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
              (iteratedCovGrad (I := I) g₀ 0 2 0
                (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) +
            operatorFieldApply (I := I) (M := M) g₀ 3 2
              (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
              (iteratedCovGrad (I := I) g₀ 0 2 1
                (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) +
            operatorFieldApply (I := I) (M := M) g₀ 4 2
              (deTurckLieSecondOrderPrincipalCoeff (I := I) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
              (iteratedCovGrad (I := I) g₀ 0 2 2
                (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
            tangentSpaceModelContinuousLinearEquiv (I := I) x w] := by
  classical
  let W : SmoothCcTensor g₀ 0 2 :=
    operatorFieldApply (I := I) (M := M) g₀ 2 2
          (deTurckLieCoeffField (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg +
            lieCorrectionZeroField (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
          (iteratedCovGrad (I := I) g₀ 0 2 0
            (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) +
        operatorFieldApply (I := I) (M := M) g₀ 3 2
          (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
          (iteratedCovGrad (I := I) g₀ 0 2 1
            (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) +
        operatorFieldApply (I := I) (M := M) g₀ 4 2
          (deTurckLieSecondOrderPrincipalCoeff (I := I) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (iteratedCovGrad (I := I) g₀ 0 2 2
            (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))
  rw [linearizedDeTurckLieAt_eq_lieSumSlope g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w hs]
  unfold lieSumSlope
  simp only [DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_repr, DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_apply]
  change (∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x v)) k *
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x w)) i *
        lieDeTurckChartSlope (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
          g_bg x i k s (extChartAt I x x)) =
    unitModel (I := I) (M := M) g₀ 2 W x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
        tangentSpaceModelContinuousLinearEquiv (I := I) x w]
  calc
    _ = ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x v)) k *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x w)) i *
          lieDeTurckChartSlope (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
            g_bg x k i s (extChartAt I x x) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
      rw [lieSlope_symm (I := I) g₀ g_bg T T'
        hδ_lt hδ hδ'_lt hδ' x i k hs]
    _ = ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x v)) k *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x w)) i *
          unitModel (I := I) (M := M) g₀ 2 W x
            ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i] := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
      rw [lieTerm_chartSlope_center_value_eq_covariantJet (I := I) g₀ g_bg T T'
        hδ_lt hδ hδ'_lt hδ' s x k i]
    _ = _ := unitModel_basis_expand_two (I := I) (M := M) g₀ W x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
        tangentSpaceModelContinuousLinearEquiv (I := I) x w]

omit [SigmaCompactSpace M] in
theorem deTurckLieZeroOrderCoefficient_path_joint
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ δ' : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M) :
    JointlySmoothCcTensorFamily g₀ 2 2 (metricPerturbationPathDomain δ δ')
      (fun s => deTurckLieCoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg +
        lieCorrectionZeroField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) := by
  have h1 := deTurckLieCoeffField_metricPerturbationPath_jointSmooth
    (I := I) g₀ T T' hδ hδ' g_bg
  have h2 := lieCorrectionZero_path_joint (I := I) g₀ T T' hδ hδ' g_bg
  exact JointlySmoothCcTensorFamily.add g₀ h1 h2

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem jointlySmooth_symmAbsorbedCoeff (g₀ : SmoothRiemannianMetric I M)
    {S : Set ℝ} (r : ℕ) (Φ : ℝ → SmoothCcTensor g₀ (2 + r) 2) (σ : Equiv.Perm (Fin (2 + r)))
    (hΦ : JointlySmoothCcTensorFamily g₀ (2 + r) 2 S Φ) :
    JointlySmoothCcTensorFamily g₀ (2 + r) 2 S (fun s => symmAbsorbedCoeff g₀ r (Φ s) σ) := by
  have hp := JointlySmoothCcTensorFamily.comp g₀ hΦ
    (JointlySmoothCcTensorFamily.const g₀ (permCoeff g₀ σ))
  simp only [operatorFieldComposition_permCoeff_right] at hp
  exact JointlySmoothCcTensorFamily.add g₀
    (JointlySmoothCcTensorFamily.smul g₀ (1 / 2) hΦ)
    (JointlySmoothCcTensorFamily.smul g₀ (1 / 2) hp)

omit [SigmaCompactSpace M] in
theorem realizedDeTurckLie_covariantJet_symmAbsorbed_permutations
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ') :
    ∃ (σ'₀ : Equiv.Perm (Fin 2)) (σ'₁ : Equiv.Perm (Fin 3)) (σ'₂ : Equiv.Perm (Fin 4)),
      JointlySmoothCcTensorFamily g₀ 2 2 (metricPerturbationPathDomain δ δ')
        (fun s => symmAbsorbedCoeff (I := I) (M := M) g₀ 0
          (deTurckLieCoeffField (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg
            + lieCorrectionZeroField (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) σ'₀) ∧
      JointlySmoothCcTensorFamily g₀ 3 2 (metricPerturbationPathDomain δ δ')
        (fun s => symmAbsorbedCoeff (I := I) (M := M) g₀ 1
          (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) σ'₁) ∧
      JointlySmoothCcTensorFamily g₀ 4 2 (metricPerturbationPathDomain δ δ')
        (fun s => symmAbsorbedCoeff (I := I) (M := M) g₀ 2
          (deTurckLieSecondOrderPrincipalCoeff (I := I) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)) σ'₂) ∧
      ∀ (s : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ (x : M) (v : Fin 2 → E),
          linearizedDeTurckLieAt g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) s =
            unitModel (I := I) (M := M) g₀ 2
              (operatorFieldApply (I := I) (M := M) g₀ 2 2
                  (symmAbsorbedCoeff (I := I) (M := M) g₀ 0
                    (deTurckLieCoeffField (I := I) (M := M) g₀
                        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg
                      + lieCorrectionZeroField (I := I) (M := M) g₀
                        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) σ'₀)
                  (iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))
                + operatorFieldApply (I := I) (M := M) g₀ 3 2
                  (symmAbsorbedCoeff (I := I) (M := M) g₀ 1
                    (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
                      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) σ'₁)
                  (iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))
                + operatorFieldApply (I := I) (M := M) g₀ 4 2
                  (symmAbsorbedCoeff (I := I) (M := M) g₀ 2
                    (deTurckLieSecondOrderPrincipalCoeff (I := I) g₀
                      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)) σ'₂)
                  (iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x v := by
  classical
  obtain ⟨σ'₀, hσ'₀⟩ :=
    exists_iteratedCovGrad_unitModel_domDomCongrSection (I := I) (M := M) g₀
      (Equiv.swap (0 : Fin 2) 1) (T - T') 0
  obtain ⟨σ'₁, hσ'₁⟩ :=
    exists_iteratedCovGrad_unitModel_domDomCongrSection (I := I) (M := M) g₀
      (Equiv.swap (0 : Fin 2) 1) (T - T') 1
  obtain ⟨σ'₂, hσ'₂⟩ :=
    exists_iteratedCovGrad_unitModel_domDomCongrSection (I := I) (M := M) g₀
      (Equiv.swap (0 : Fin 2) 1) (T - T') 2
  refine ⟨σ'₀, σ'₁, σ'₂,
    jointlySmooth_symmAbsorbedCoeff (I := I) g₀ 0 _ σ'₀
      (deTurckLieZeroOrderCoefficient_path_joint (I := I) g₀ T T' hδ
        hδ' g_bg),
    jointlySmooth_symmAbsorbedCoeff (I := I) g₀ 1 _ σ'₁
      (deTurckLieFirstOrderCoeff_metricPerturbationPath_jointSmooth (I := I) g₀ T T' hδ hδ' g_bg),
    jointlySmooth_symmAbsorbedCoeff (I := I) g₀ 2 _ σ'₂
      (deTurckLieSecondOrderPrincipalCoeff_metricPerturbationPath_jointSmooth (I := I) g₀ T T' hδ hδ'),
    ?_⟩
  intro s hs x v
  have habs0 := symmAbsorbedCoeff_operatorFieldApplication_eq (I := I) (M := M) g₀ 0 (T - T')
    (deTurckLieCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg
      + lieCorrectionZeroField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) σ'₀ hσ'₀ x v
  have habs1 := symmAbsorbedCoeff_operatorFieldApplication_eq (I := I) (M := M) g₀ 1 (T - T')
    (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) σ'₁ hσ'₁ x v
  have habs2 := symmAbsorbedCoeff_operatorFieldApplication_eq (I := I) (M := M) g₀ 2 (T - T')
    (deTurckLieSecondOrderPrincipalCoeff (I := I) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)) σ'₂ hσ'₂ x v
  rw [linearizedDeTurckLieAt_eq_covariantJet g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x _ _ hs]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [show ![v 0, v 1] = v by funext i; fin_cases i <;> rfl]
  simp only [unitModel_add, add_apply]
  rw [habs0, habs1, habs2]

end DifferentialGeometry.Analysis.Spectral

end
