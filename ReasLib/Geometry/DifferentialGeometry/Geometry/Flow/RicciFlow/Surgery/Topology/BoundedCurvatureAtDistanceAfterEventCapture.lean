/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.Trace.Distortion
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFirstLoss
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessClosedBallJets

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace Manifold Bundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private local instance : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp⟩
private local instance : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem _root_.DifferentialGeometry.Topology.ClosedOrientedManifold.exists_first_touch_of_not_subset (P : OrientedThreeStage.{u})
    (g : P.Metric) (U : Opens P.Carrier) {y : P.Carrier} (hy : y ∈ U) {r : ℝ}
    (hnot : ¬ riemannianBallOf g y r ⊆ U) :
    ∃ q : P.Carrier, q ∉ U ∧ ∃ d : ℝ, 0 < d ∧ d < r ∧
      riemannianEDistOf g y q = ENNReal.ofReal d ∧ riemannianBallOf g y d ⊆ U ∧
      q ∈ closure (riemannianBallOf g y d) := by
  have hcomplete : RiemannianMetricComplete g := by
    refine ⟨?_⟩
    infer_instance
  obtain ⟨z, hz, hzU⟩ := not_subset.mp hnot
  have hK : IsCompact ((U : Set P.Carrier)ᶜ) := U.isOpen.isClosed_compl.isCompact
  have hcont : Continuous fun q => riemannianEDistOf g y q :=
    Geometry.Riemannian.continuous_riemannianEDist g y
  obtain ⟨q, hqK, hmin⟩ := hK.exists_isMinOn ⟨z, hzU⟩ hcont.continuousOn
  have hqz : riemannianEDistOf g y q < ENNReal.ofReal r := (hmin hzU).trans_lt hz
  let _ : TopologicalSpace.MetrizableSpace P.Carrier :=
    Manifold.metrizableSpace ThreeModel P.Carrier
  let _ : RegularSpace P.Carrier := inferInstance
  let _ : RiemannianBundle (fun x : P.Carrier => TangentSpace ThreeModel x) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ThreeSpace
      (fun x : P.Carrier => TangentSpace ThreeModel x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  obtain ⟨c, hc, hball⟩ := setOfPred_riemannianEDist_lt_subset_nhds ThreeModel
    (U.isOpen.mem_nhds hy)
  have hcq : (c : ℝ≥0∞) ≤ riemannianEDistOf g y q := by
    by_contra hlt
    exact hqK (hball (not_le.mp hlt))
  have hne : riemannianEDistOf g y q ≠ ⊤ := ne_top_of_lt hqz
  set d := (riemannianEDistOf g y q).toReal with hd
  have hdeq : riemannianEDistOf g y q = ENNReal.ofReal d := (ENNReal.ofReal_toReal hne).symm
  have hdpos : 0 < d := by
    have h0 : (0 : ℝ≥0∞) < riemannianEDistOf g y q :=
      lt_of_lt_of_le (by exact_mod_cast hc) hcq
    exact ENNReal.toReal_pos h0.ne' hne
  have hdr : d < r := by
    rw [hdeq] at hqz
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hdpos.le).mp hqz
  have hsub : riemannianBallOf g y d ⊆ U := by
    intro w hw
    by_contra hwU
    have h1 : riemannianEDistOf g y q ≤ riemannianEDistOf g y w := hmin hwU
    have h2 : riemannianEDistOf g y w < ENNReal.ofReal d := hw
    rw [hdeq] at h1
    exact (not_lt_of_ge h1) h2
  refine ⟨q, hqK, d, hdpos, hdr, hdeq, hsub, ?_⟩
  rw [closure_riemannianBallOf g hcomplete y hdpos]
  change riemannianEDistOf g y q ≤ ENNReal.ofReal d
  exact hdeq.le

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})

theorem not_regularCrossing_of_not_mem_backwardSurvivorDomain (j : Fin H.eventCount)
    {q : (H.stage j.succ).Carrier}
    (hq : q ∉ H.toHistory.backwardSurvivorDomain j.castSucc j.succ j.castSucc_lt_succ.le) :
    ∀ p' : (H.stage j.castSucc).Carrier, ¬ (H.toHistory.event j).RegularCrossing p' q :=
  fun p' hp' => hq ⟨(BackwardPointTrace.singleton H.toHistory j.castSucc p').append q hp'⟩

theorem capWindowPoint_at_event_of_not_regularCrossing {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow) (j : Fin H.eventCount)
    {y : (H.stage j.succ).Carrier}
    (hy : ∀ p' : (H.stage j.castSucc).Carrier, ¬ (H.toHistory.event j).RegularCrossing p' y)
    {Dcap θ : ℝ} (hD : StandardCap.transitionEnd < Dcap + 1) (hθ : 0 ≤ θ) :
    H.CapWindowPoint records j.succ y (H.time j.succ) Dcap θ := by
  obtain ⟨b, zc, hzc⟩ := (records j).exists_cap_of_not_regularCrossing_target hy
  obtain ⟨-, -, -, -, -, -, -, hcap⟩ := hcan j b
  obtain ⟨x, hxn, hx⟩ := hcap zc
  refine ⟨j, le_rfl, BackwardPointTrace.singleton H.toHistory j.succ y, b, x,
    (BackwardPointTrace.singleton H.toHistory j.succ y).endpoint_eq.trans (hzc.trans hx.symm),
    hxn.trans_lt hD, ?_⟩
  rw [sub_self]
  exact mul_nonneg hθ (inv_nonneg.mpr ((records j).static b).neck.scale_pos.le)

theorem capWindowPoint_at_event_of_edist_le {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    (hacc : p.modelAccuracy ≤ 1 / 2) (j : Fin H.eventCount)
    {y q : (H.stage j.succ).Carrier}
    (hq : ∀ p' : (H.stage j.castSucc).Carrier, ¬ (H.toHistory.event j).RegularCrossing p' q)
    {M dd Dcap θ : ℝ} (hM : metricScalarAt (H.initialMetric j.succ) q ≤ M)
    (hnear : riemannianEDistOf (H.initialMetric j.succ) q y ≤ ENNReal.ofReal dd)
    (hdd : 0 ≤ dd) (hwin : 2 * StandardCap.transitionEnd + Real.sqrt (8 * M) * dd < Dcap)
    (hDmodel : Dcap ≤ p.modelRadius) (hθ : 0 ≤ θ) :
    H.CapWindowPoint records j.succ y (H.time j.succ) Dcap θ := by
  obtain ⟨b, zc, hzc⟩ := (records j).exists_cap_of_not_regularCrossing_target hq
  obtain ⟨-, -, -, -, -, -, -, hcap⟩ := hcan j b
  obtain ⟨xz, hxzn, hxz⟩ := hcap zc
  have hspos : 0 < ((records j).static b).neck.scale := ((records j).static b).neck.scale_pos
  have hsM : ((records j).static b).neck.scale ≤ 4 * M := by
    have h2 : metricScalarAt ((records j).static b).witness.metric
        (((records j).static b).witness.cap zc) ≤ M := by
      rw [((records j).static b).scalar_eq, ← hzc, H.toHistory.event_output j]
      exact hM
    linarith [hscale j b zc]
  obtain ⟨x, hxn, hxeq⟩ := Internal.exists_window_point_of_edist_le H records hcan hacc j b hsM le_rfl
    hDmodel xz hxzn y (by rw [hxz, ← hzc]; exact hnear) hdd hwin
  refine ⟨j, le_rfl, BackwardPointTrace.singleton H.toHistory j.succ y, b, x,
    (BackwardPointTrace.singleton H.toHistory j.succ y).endpoint_eq.trans hxeq.symm,
    by linarith, ?_⟩
  rw [sub_self]
  exact mul_nonneg hθ (inv_nonneg.mpr hspos.le)

end RetainedCoreHistory

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
