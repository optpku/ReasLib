/-
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointClusterSet.Basic
public import ReasLib.Optimization.DFP.TwoPhaseControls.SlowCurve.InvariantGraph
import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointDistance
import ReasLib.Optimization.DFP.TwoPhaseControls.SlowCurve.ScaleAsymptotics
import Mathlib.Tactic.NormNum

public section

open Filter
open scoped Asymptotics Topology

namespace DFP.TwoLeg.SlowCurve

/-- If the centers and amplitudes of a sufficiently small invariant slow-curve orbit
converge and the limiting amplitude is positive, every `atTop` cluster point of
the full endpoint sequence belongs to the limiting circle. -/
theorem endpointClusterPt_mem_limitCircle (curve : DFP.TwoLeg.SlowCurve) :
    ∃ εbar ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ ε₀ ∈ Set.Ioc 0 εbar,
      let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
      ∀ Clim : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun j : ℕ ↦ (orbit.state j).center) atTop (𝓝 Clim) →
          ∀ Glim > 0,
            Tendsto (fun j : ℕ ↦ (orbit.state j).amplitude) atTop (𝓝 Glim) →
              ∀ x, MapClusterPt x atTop orbit.endpoint →
                x ∈ DFP.TwoPhaseOrbit.limitCircle Clim Glim := by
  obtain ⟨ηDistance, hηDistance, hDistance⟩ :=
    DFP.TwoPhaseOrbit.slowCurveEndpointLimitCircleDistanceEquivalent
      curve.shape curve.high curve.isInvariant curve.shapeRemainder curve.highRemainder
  obtain ⟨ηScale, hηScale, hScale⟩ := curve.scaleTendstoZero
  let εbar := min ηDistance ηScale
  refine ⟨εbar, ⟨lt_min hηDistance.1 hηScale.1, (min_le_left _ _).trans_lt hηDistance.2⟩, ?_⟩
  intro ε₀ hε₀
  dsimp only
  let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
  have hεDistance : ε₀ ∈ Set.Ioc 0 ηDistance :=
    ⟨hε₀.1, hε₀.2.trans (min_le_left _ _)⟩
  have hεScale : ε₀ ∈ Set.Ioc 0 ηScale :=
    ⟨hε₀.1, hε₀.2.trans (min_le_right _ _)⟩
  intro Clim hClim Glim hGlim hGlimTendsto x hx
  have hDistanceEq :
      (fun k : ℕ ↦ Metric.infDist (orbit.endpoint k)
          (DFP.TwoPhaseOrbit.limitCircle Clim Glim)) ~[atTop]
        (fun k : ℕ ↦ (13 / 3 : ℝ) * Glim * (orbit.state (k / 2)).ε) := by
    simpa only [orbit] using
      hDistance ε₀ hεDistance Clim hClim Glim hGlim hGlimTendsto
  have hcoord (j : ℕ) :
      (orbit.state j).ε =
        (DFP.TwoLeg.stateMap^[j]
          (ε₀, curve.shape ε₀, curve.high ε₀)).1 := by
    have hraw := DFP.TwoPhaseOrbit.ofSlowCurve_coordinates
      curve.shape curve.high ε₀ j
    have hraw' : (orbit.state j).coordinates =
        DFP.TwoLeg.stateMap^[j]
          (ε₀, curve.shape ε₀, curve.high ε₀) := by
      simpa only [orbit] using hraw
    simpa only [DFP.TwoPhaseOrbit.State.coordinates_def] using
      congrArg Prod.fst hraw'
  have hScaleZero : Tendsto (fun j : ℕ ↦ (orbit.state j).ε) atTop (𝓝 0) :=
    (hScale ε₀ hεScale).congr' (Eventually.of_forall (fun j ↦ (hcoord j).symm))
  have hFlatScaleZero : Tendsto (fun k : ℕ ↦ (orbit.state (k / 2)).ε)
      atTop (𝓝 0) :=
    hScaleZero.comp (Nat.tendsto_div_const_atTop (by norm_num))
  have hDistanceModelZero : Tendsto
      (fun k : ℕ ↦ (13 / 3 : ℝ) * Glim * (orbit.state (k / 2)).ε)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul hFlatScaleZero : Tendsto
        (fun k : ℕ ↦ (13 / 3 : ℝ) * Glim * (orbit.state (k / 2)).ε)
          atTop (𝓝 (((13 / 3 : ℝ) * Glim) * 0)))
  exact DFP.TwoPhaseOrbit.mapClusterPt_mem_of_tendsto_infDist
    (DFP.TwoPhaseOrbit.isClosed_limitCircle Clim Glim hGlim)
    (DFP.TwoPhaseOrbit.limitCircle_nonempty Clim Glim hGlim)
    hx (hDistanceEq.symm.tendsto_nhds hDistanceModelZero)

/-- If the centers and amplitudes of a sufficiently small invariant slow-curve orbit
converge and the limiting amplitude is positive, the union of the limiting circle
and the full endpoint range is closed. -/
theorem isClosed_closedSetCandidate (curve : DFP.TwoLeg.SlowCurve) :
    ∃ εbar ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ ε₀ ∈ Set.Ioc 0 εbar,
      let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
      ∀ Clim : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun j : ℕ ↦ (orbit.state j).center) atTop (𝓝 Clim) →
          ∀ Glim > 0,
            Tendsto (fun j : ℕ ↦ (orbit.state j).amplitude) atTop (𝓝 Glim) →
              IsClosed (orbit.closedSetCandidate Clim Glim) := by
  obtain ⟨εbar, hεbar, hcluster⟩ := curve.endpointClusterPt_mem_limitCircle
  refine ⟨εbar, hεbar, ?_⟩
  intro ε₀ hε₀
  dsimp only
  intro Clim hClim Glim hGlim hGlimTendsto
  exact DFP.TwoPhaseOrbit.isClosed_closedSetCandidate
    (DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀) Clim Glim hGlim
    (hcluster ε₀ hε₀ Clim hClim Glim hGlim hGlimTendsto)

end DFP.TwoLeg.SlowCurve
