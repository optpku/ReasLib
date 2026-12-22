/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalAction
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.PrefixMinimality
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.ContinuousMap.Ordered
import ReasLib.Geometry.DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.MetricSpace.HausdorffDistance
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.CarrierBaseTime
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalClosedSolution
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.LocalPullback
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.Manifold.AbsolutelyContinuous
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.CarrierC1RegularityJointMetric

noncomputable section

open Set Filter Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff Topology Interval

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

end

set_option autoImplicit false
noncomputable section

open Set Filter Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff Topology Interval

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

open DifferentialGeometry.Topology.ClosedOrientedManifold
open DifferentialGeometry.Topology.ClosedOrientedManifold.IncomingSlab

universe uIncomingClosedC1
variable {P : OrientedThreeStage.{uIncomingClosedC1}} {a s : ℝ}

theorem _root_.DifferentialGeometry.Topology.ClosedOrientedManifold.IncomingSlab.contMDiffOn_one_of_action_minimal
    (G : P.IncomingSlab a s) {T u v : ℝ} {alpha : ℝ → P.Carrier}
    (huv : u < v)
    (hclock : ∀ r ∈ Icc u v, T - r ^ 2 ∈ Ico a s)
    (halpha : Manifold.absolutelyContinuousOnInterval ThreeModel alpha u v)
    (hint : IntervalIntegrable (lRegularizedLagrangian G.flow T alpha) volume u v)
    (hmin : ∀ beta : ℝ → P.Carrier,
      Manifold.absolutelyContinuousOnInterval ThreeModel beta u v →
      IntervalIntegrable (lRegularizedLagrangian G.flow T beta) volume u v →
      beta u = alpha u → beta v = alpha v →
      lRegularizedAction G.flow T alpha u v ≤ lRegularizedAction G.flow T beta u v) :
    ContMDiffOn 𝓘(ℝ, ℝ) ThreeModel 1 alpha (Icc u v) := by
  let : TopologicalSpace.MetrizableSpace P.Carrier := Manifold.metrizableSpace ThreeModel P.Carrier
  have hreg (r : ℝ) (hr : r ∈ Ioo u v) :
      T - r ^ 2 ∈ (RealTimeInterval.closedOpen a s G.lt).regular := by
    change a < T - r ^ 2 ∧ T - r ^ 2 < s
    have hlower : a < T - r ^ 2 := by
      by_cases hr0 : 0 ≤ r
      · have hsq := (sq_lt_sq₀ hr0 (hr0.trans hr.2.le)).mpr hr.2
        have hv := hclock v ⟨huv.le, le_rfl⟩
        linarith only [hsq, hv.1]
      · have hu0 := hr.1.trans (lt_of_not_ge hr0)
        have hsq : r ^ 2 < u ^ 2 := by
          simpa only [neg_sq] using
            (sq_lt_sq₀ (neg_nonneg.mpr (lt_of_not_ge hr0).le)
              (neg_nonneg.mpr hu0.le)).mpr (neg_lt_neg hr.1)
        have hu := hclock u ⟨le_rfl, huv.le⟩
        linarith only [hsq, hu.1]
    exact ⟨hlower, (hclock r (Ioo_subset_Icc_self hr)).2⟩
  apply lMinCurve_c1_of_absolutelyContinuousOnInterval_of_jointContMDiffOn_metric
    G.flow G.equation T u v huv alpha halpha hint (Ico a s) Subset.rfl
    hclock hreg G.smoothUpTo.jointContMDiffOn
  intro beta hbeta hbu hbv
  have hbetaInt : IntervalIntegrable (lRegularizedLagrangian G.flow T beta) volume u v := by
    have hc := lRegularizedLagrangian_continuousOn_carrier G.flow G.equation beta hbeta
    exact (hc.comp (f := fun r : ℝ => (T, r))
      (continuous_const.prodMk continuous_id).continuousOn hclock).intervalIntegrable_of_Icc huv.le
  exact hmin beta (Manifold.absolutelyContinuousOnInterval_of_contMDiffOn hbeta.contMDiffOn)
    hbetaInt hbu hbv

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

open DifferentialGeometry.Topology.ClosedOrientedManifold
open DifferentialGeometry.Topology.ClosedOrientedManifold.IncomingSlab

universe uIncomingFullC1
variable {P : OrientedThreeStage.{uIncomingFullC1}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem _root_.DifferentialGeometry.Topology.ClosedOrientedManifold.IncomingSlab.TerminalLimitMetric.contMDiffOn_one_of_action_minimal
    (L : G.TerminalLimitMetric) {T u v : ℝ} {alpha : ℝ → P.Carrier}
    (hu : 0 ≤ u) (huv : u < v) (hTu : T - u ^ 2 = s) (ha : a ≤ T - v ^ 2)
    (halpha : Manifold.absolutelyContinuousOnInterval ThreeModel alpha u v)
    (hint : IntervalIntegrable (lRegularizedLagrangian G.flow T alpha) volume u v)
    (hterminal : alpha u ∈ G.terminalRegularOpen)
    (hmin : ∀ beta : ℝ → P.Carrier,
      Manifold.absolutelyContinuousOnInterval ThreeModel beta u v →
      IntervalIntegrable (lRegularizedLagrangian G.flow T beta) volume u v →
      beta u = alpha u → beta v = alpha v →
      lRegularizedAction G.flow T alpha u v ≤ lRegularizedAction G.flow T beta u v) :
    ContMDiffOn 𝓘(ℝ, ℝ) ThreeModel 1 alpha (Icc u v) := by
  obtain ⟨d, hd, hprefix⟩ :=
    L.exists_contMDiffOn_one_collar_of_action_minimal hu huv hTu ha halpha hint hterminal hmin
  obtain ⟨c, huc, hcd⟩ := exists_between hd.1
  have hcv : c < v := hcd.trans hd.2
  have hclock (r : ℝ) (hr : r ∈ Icc c v) : T - r ^ 2 ∈ Ico a s := by
    have hr0 := hu.trans (huc.le.trans hr.1)
    have hsqv := (sq_le_sq₀ hr0 (hr0.trans hr.2)).mpr hr.2
    have hsqu := (sq_lt_sq₀ hu hr0).mpr (huc.trans_le hr.1)
    exact ⟨by linarith only [ha, hsqv], by linarith only [hTu, hsqu]⟩
  have halphaTail : Manifold.absolutelyContinuousOnInterval ThreeModel alpha c v :=
    Manifold.absolutelyContinuousOnInterval_mono halpha (by
      simpa only [uIcc_of_le hcv.le, uIcc_of_le huv.le] using Icc_subset_Icc huc.le le_rfl)
  have hintTail : IntervalIntegrable (lRegularizedLagrangian G.flow T alpha) volume c v :=
    hint.mono_set (by
      simpa only [uIcc_of_le hcv.le, uIcc_of_le huv.le] using Icc_subset_Icc huc.le le_rfl)
  have hminTail := lRegularizedAction_minimal_on_subinterval_of_absolutelyContinuousOnInterval
    G.flow T u c v v huc.le hcv.le le_rfl alpha halpha hint hmin
  have htail := G.contMDiffOn_one_of_action_minimal hcv
    hclock halphaTail hintTail hminTail
  intro r hr
  by_cases hrd : r < d
  · apply (hprefix r ⟨hr.1, hrd.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hrd)] with x hx hxd
    exact ⟨hx.1, hxd.le⟩
  · have hcr : c < r := hcd.trans_le (not_lt.mp hrd)
    apply (htail r ⟨hcr.le, hr.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hcr)] with x hx hcx
    exact ⟨hcx.le, hx.2⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

end
