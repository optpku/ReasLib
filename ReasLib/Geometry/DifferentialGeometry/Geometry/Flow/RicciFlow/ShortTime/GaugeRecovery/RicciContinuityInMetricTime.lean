/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.TensorContinuity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.Regularity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.DeTurck.PullbackEvaluationChainRule
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Naturality
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.Derivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation.DeTurckNonlinearity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.EigenCombination
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.MatrixChartIdentification
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.VectorField.MetricContinuity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.Ricci
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisIdentity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Coordinates.ScalarTrace
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.ChartLocalPicard
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.ChartOverlapUniqueness
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Regularity.IntegralCurveFromJointC1
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.GlobalClosedManifold
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.GaugeRecovery.RicciFlowPdeAtZero
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.ChristoffelDerivative

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff NNReal ENNReal Topology BigOperators
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem chartRicci_jointContinuousOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (Sp : Set (ℝ × M))
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (i k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      chartRicciTensor (I := I) (g_DT q.1) α i k (extChartAt I α q.2)) Sp :=
  (ChartGramJetContinuousOn.of_iteratedFDeriv
    (g := fun q : ℝ × M => g_DT q.1) (α := α) (y := fun q => extChartAt I α q.2) (S := Sp)
    (fun q hq => chartLeviCivitaGoodSet_extChartAt_mem_interior (hgood q hq)) h0 h1 h2).ricci i k

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem chartRiemann_jointContinuousOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (Sp : Set (ℝ × M))
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (i j k r : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      chartRiemannTensor (I := I) (g_DT q.1) α i j k r (extChartAt I α q.2)) Sp :=
  (ChartGramJetContinuousOn.of_iteratedFDeriv
    (g := fun q : ℝ × M => g_DT q.1) (α := α) (y := fun q => extChartAt I α q.2) (S := Sp)
    (fun q hq => chartLeviCivitaGoodSet_extChartAt_mem_interior (hgood q hq)) h0 h1 h2).riemann i j k r

namespace MovingPushforwardContinuity

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem moving_chartCoord_jointContinuousWithinAt
    (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M)) (x₀ : M) (i : Fin (Module.finrank ℝ E)) (α : M)
    (S : Set (ℝ × M)) (p₀ : ℝ × M)
    (hbase0 : (Φ_fam p₀.1 : M → M) p₀.2 ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (horbit : ContinuousWithinAt (fun p : ℝ × M => (Φ_fam p.1 : M → M) p.2) S p₀)
    (htotal : ContinuousWithinAt
      (fun p : ℝ × M => (TotalSpace.mk' E ((Φ_fam p.1 : M → M) p.2)
        (mfderiv I I (Φ_fam p.1 : M → M) p.2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2))
          : TangentBundle I M)) S p₀) :
    ContinuousWithinAt
      (fun p : ℝ × M => (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
        ((Φ_fam p.1 : M → M) p.2)
        (mfderiv I I (Φ_fam p.1 : M → M) p.2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2))) S p₀ := by
  classical
  set e := trivializationAt E (TangentSpace I) α with he
  set F : ℝ × M → TangentBundle I M := fun p : ℝ × M =>
    (TotalSpace.mk' E ((Φ_fam p.1 : M → M) p.2)
      (mfderiv I I (Φ_fam p.1 : M → M) p.2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2))
        : TangentBundle I M) with hF
  have hsrc0 : F p₀ ∈ e.source := by
    rw [he, Bundle.Trivialization.mem_source]; exact hbase0
  have hcontTriv : ContinuousWithinAt (fun b : TangentBundle I M => (e b).2) e.source (F p₀) :=
    (e.continuousOn.continuousWithinAt hsrc0).snd
  have hpre : F ⁻¹' e.source ∈ nhdsWithin p₀ S :=
    htotal.preimage_mem_nhdsWithin (e.open_source.mem_nhds hsrc0)
  have hcomp : ContinuousWithinAt (fun p : ℝ × M => (e (F p)).2) S p₀ :=
    hcontTriv.comp_of_preimage_mem_nhdsWithin htotal hpre
  refine hcomp.congr_of_eventuallyEq ?_ ?_
  · have hbnhds : e.baseSet ∈ nhds ((Φ_fam p₀.1 : M → M) p₀.2) := e.open_baseSet.mem_nhds hbase0
    have hpb : (fun p : ℝ × M => (Φ_fam p.1 : M → M) p.2) ⁻¹' e.baseSet ∈ nhdsWithin p₀ S :=
      horbit.preimage_mem_nhdsWithin hbnhds
    filter_upwards [hpb] with p hs
    change e.continuousLinearMapAt ℝ ((Φ_fam p.1 : M → M) p.2)
        (mfderiv I I (Φ_fam p.1 : M → M) p.2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2))
          = (e (F p)).2
    rw [hF, e.apply_eq_prod_continuousLinearEquivAt ℝ _ hs,
      e.coe_continuousLinearEquivAt_eq (R := ℝ) hs]
  · change e.continuousLinearMapAt ℝ ((Φ_fam p₀.1 : M → M) p₀.2)
        (mfderiv I I (Φ_fam p₀.1 : M → M) p₀.2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p₀.2))
          = (e (F p₀)).2
    rw [hF, e.apply_eq_prod_continuousLinearEquivAt ℝ _ hbase0,
      e.coe_continuousLinearEquivAt_eq (R := ℝ) hbase0]

end MovingPushforwardContinuity

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem gfam_inner_continuous_on
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M)) (x : M) (v w : TangentSpace I x)
    (hg_joint : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × M =>
          DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j
            (extChartAt I α q.2))
        (Set.Icc 0 T ×ˢ (chartAt H α).source))
    (hΦ_orbit : ∀ y : M,
      ContinuousOn (fun s : ℝ => (Φ_fam s : M → M) y) (Set.Ico 0 T))
    (hΦ_total : ∀ (y : M) (u : TangentSpace I y),
      ContinuousOn
        (fun s : ℝ => (TotalSpace.mk' E ((Φ_fam s : M → M) y)
          (mfderiv I I (Φ_fam s : M → M) y u) : TangentBundle I M)) (Set.Ico 0 T)) :
    ContinuousOn
      (fun s : ℝ => (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)).inner x v w)
      (Set.Ico 0 T) := by
  have ht : tensor0SFamilyContinuousOnSet (I := I) 2 (Set.Icc 0 T)
      (fun t y => Tensor0SBundle.metricTensorField (g_DT t) y) := by
    apply metricTensorCont_of_chartGram_on g_DT
    intro a i j
    rw [trivializationAt_baseSet_eq_chartAt_source]
    refine (hg_joint a i j).congr ?_
    intro q hq
    have hx : q.2 ∈ (extChartAt I a).source := by
      rw [extChartAt_source]
      exact hq.2
    dsimp only
    rw [chartGramOnE_def, (extChartAt I a).left_inv hx]
  rw [pullbackMetric_inner_funext g_DT Φ_fam x v w]
  exact ht.eval₂_continuousOn (τ := id) (b := fun s => Φ_fam s x)
    (v := fun s => mfderiv I I (Φ_fam s : M → M) x v)
    (w := fun s => mfderiv I I (Φ_fam s : M → M) x w)
    continuousOn_id (fun _ hs => Set.Ico_subset_Icc_self hs)
    (hΦ_orbit x) (hΦ_total x v) (hΦ_total x w)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem ricci_gfam_continuous_on
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M)) (x : M) (v w : TangentSpace I x)
    (hC2 : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)) (k : ℕ), k ≤ 2 →
        ContinuousOn
          (fun q : ℝ × M => iteratedFDeriv ℝ k
            (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j)
            (extChartAt I α q.2))
          (Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α))
    (hΦ0 : ∀ y : M,
      ContinuousOn (fun s : ℝ => (Φ_fam s : M → M) y) (Set.Ico 0 T))
    (hΦ_total : ∀ (y : M) (u : TangentSpace I y),
      ContinuousOn
        (fun s : ℝ => (TotalSpace.mk' E ((Φ_fam s : M → M) y)
          (mfderiv I I (Φ_fam s : M → M) y u) : TangentBundle I M)) (Set.Ico 0 T)) :
    ContinuousOn
      (fun s : ℝ => ricciTensor (I := I)
        (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)) x v w)
      (Set.Ico 0 T) := by
  have ht := metricRicciAt_continuous_of_chart (K := Set.Icc 0 T) g_DT
    (chartLeviCivitaGoodSet (I := I)) (fun a => (chartLeviCivitaGoodSet_isOpen (I := I) a).mem_nhds
      (self_mem_chartLeviCivitaGoodSet a)) (fun _ => Set.Subset.refl _)
    (fun a => chartRicci_jointContinuousOn g_DT a _ (fun _ hq => hq.2)
      (fun i j => hC2 a i j 0 (by decide)) (fun i j => hC2 a i j 1 (by decide))
      (fun i j => hC2 a i j 2 (by decide)))
  have heval := ht.eval₂_continuousOn (τ := id) (b := fun s => Φ_fam s x)
    (v := fun s => mfderiv I I (Φ_fam s : M → M) x v)
    (w := fun s => mfderiv I I (Φ_fam s : M → M) x w)
    continuousOn_id (fun _ hs => Set.Ico_subset_Icc_self hs)
    (hΦ0 x) (hΦ_total x v) (hΦ_total x w)
  refine heval.congr fun s _ => ?_
  exact (ricciTensor_pullback (g_DT s) (Φ_fam s) x v w).trans
    (metricRicciAt_apply_pair (g_DT s) (Φ_fam s x) _ _).symm

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricci_continuous_in_metric_time
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ) (x : M) (v w : TangentSpace I x)
    (hC2 : ∀ (α : M) (y : M), y ∈ chartLeviCivitaGoodSet (I := I) α →
      ∀ i j : Fin (Module.finrank ℝ E), ∀ k : ℕ, k ≤ 2 →
        ContinuousOn
          (fun s : ℝ => iteratedFDeriv ℝ k
            (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT s) α i j)
            (extChartAt I α y))
          (Set.Icc 0 T)) :
    ContinuousOn (fun s : ℝ => ricciTensor (I := I) (g_DT s) x v w) (Set.Icc 0 T) := by
  have hx := self_mem_chartLeviCivitaGoodSet (I := I) x
  have h := ChartGramJetContinuousOn.of_iteratedFDeriv
    (g := g_DT) (α := x) (y := fun _ => extChartAt I x x) (S := Set.Icc 0 T)
    (fun _ _ => chartLeviCivitaGoodSet_extChartAt_mem_interior hx)
    (fun i j => hC2 x x hx i j 0 (by decide)) (fun i j => hC2 x x hx i j 1 (by decide))
    (fun i j => hC2 x x hx i j 2 (by decide))
  simp_rw [fun s => ricciTensor_eq_chartRicciSwap_of_basis_identity (I := I) (g_DT s) x
    (chartRiemannBasisIdentity_LeviCivita (I := I) (g_DT s) x) v w]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun k _ =>
    continuousOn_const.mul (h.ricci i k)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciChartFrameComp_jointContinuousOn [I.Boundaryless]
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (Sp : Set (ℝ × M))
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      ricciTensor (I := I) (g_DT q.1) q.2
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i q.2)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j q.2)) Sp :=
  (chartRicci_jointContinuousOn g_DT α Sp hgood h0 h1 h2 i j).congr
    (fun q hq => ricciTensor_chartBasisVec_alpha_eq (I := I) (g_DT q.1) α i j (hgood q hq))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [SigmaCompactSpace M] in
theorem chartScalar_jointContinuousOn [I.Boundaryless]
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (Sp : Set (ℝ × M))
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp) :
    ContinuousOn (fun q : ℝ × M => metricScalarAt (I := I) (g_DT q.1) q.2) Sp := by
  have h := ChartGramJetContinuousOn.of_iteratedFDeriv
    (g := fun q : ℝ × M => g_DT q.1) (α := α) (y := fun q => extChartAt I α q.2) (S := Sp)
    (fun q hq => chartLeviCivitaGoodSet_extChartAt_mem_interior (hgood q hq)) h0 h1 h2
  refine ContinuousOn.congr ?_ fun q hq => metricScalar_chartTrace_eq (g_DT q.1) α (hgood q hq)
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    (h.inv i j).mul (ricciChartFrameComp_jointContinuousOn g_DT α Sp hgood h0 h1 h2 i j)

open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients in
omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem lieDeriv_deTurckVF_continuous_in_metric_time
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (x : M) (v w : TangentSpace I x)
    (hC2 : ∀ (α : M) (y : M), y ∈ chartLeviCivitaGoodSet (I := I) α →
      ∀ i j : Fin (Module.finrank ℝ E), ∀ k : ℕ, k ≤ 2 →
        ContinuousOn
          (fun s : ℝ => iteratedFDeriv ℝ k
            (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT s) α i j)
            (extChartAt I α y))
          (Set.Icc 0 T)) :
    ContinuousOn (fun s : ℝ =>
      lieDerivMetric (I := I) (g_DT s)
        (deTurckVF (I := I) (g_DT s) g_bg) x v w) (Set.Icc 0 T) := by
  have hx := self_mem_chartLeviCivitaGoodSet (I := I) x
  have h := ChartGramJetContinuousOn.of_iteratedFDeriv
    (g := g_DT) (α := x) (y := fun _ => extChartAt I x x) (S := Set.Icc 0 T)
    (fun _ _ => chartLeviCivitaGoodSet_extChartAt_mem_interior hx)
    (fun i j => hC2 x x hx i j 0 (by decide)) (fun i j => hC2 x x hx i j 1 (by decide))
    (fun i j => hC2 x x hx i j 2 (by decide))
  have hb := ChartGramJetContinuousOn.const g_bg continuousOn_const h.mem
  simp_rw [lieDerivMetric_apply, lieDerivMetricMatrix_def_chart,
    chartLieDerivMetricMatrix_deTurckVF_eq_chartLieDeTurckComp (I := I) _ g_bg x _ _ hx]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul (h.lieDeTurck hb i j)

end DifferentialGeometry.PDE.RicciFlow
