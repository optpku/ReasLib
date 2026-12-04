/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/DFPWolfe/A_uniformly_convex_counterexample_to_global_convergence_of_DFP_under_weak_Wolfe_/Lemma_5_6_Support_distance_is_comparable_to_the_cycle_scale.lean
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointBump
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointIsolation.SupportDistance

/-!
# Distance from endpoint bump supports to the limiting circle

Consider a sufficiently small invariant slow-curve orbit whose centers
converge and whose amplitudes tend to a positive limit. The topological support
of each endpoint bump lies in its interpolation ball. Eventually, every point
of that support has distance to the limiting circle between two positive
multiples of the scale of the endpoint's cycle. The same constants work for
both endpoint phases.
-/

public section

noncomputable section

open Filter
open scoped Asymptotics Topology

namespace DFP.TwoPhaseOrbit

/-- For sufficiently small initial scales on an invariant slow curve with the stated
fifth-order remainders, assume the orbit centers converge and the amplitudes converge
to a positive limit. Eventually the infimum distance from each point in the topological
support of the endpoint bump to the limiting circle lies between positive multiples of
the cycle scale. -/
theorem slowCurveEndpointBumpSupportDistanceBounds (p h : ℝ → ℝ)
    (h_invariant :
      (fun ε ↦ DFP.TwoLeg.stateMap (ε, p ε, h ε)) =ᶠ[𝓝 0]
        (fun ε ↦
          let ε' := (DFP.TwoLeg.stateMap (ε, p ε, h ε)).1
          (ε', p ε', h ε')))
    (h_pJet :
      (fun ε : ℝ ↦ p ε - (2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5))
    (h_hJet : (fun ε : ℝ ↦ h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 5)) :
    ∃ εbar ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ ε₀ ∈ Set.Ioc 0 εbar,
      let orbit := DFP.TwoPhaseOrbit.ofSlowCurve p h ε₀
      ∀ Clim : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun j : ℕ ↦ (orbit.state j).center) atTop (𝓝 Clim) →
          ∀ Glim > 0,
            Tendsto (fun j : ℕ ↦ (orbit.state j).amplitude) atTop (𝓝 Glim) →
              ∃ cLower > 0, ∃ cUpper > 0,
                ∀ᶠ k : ℕ in atTop, ∀ z ∈ tsupport (orbit.endpointBump Clim Glim k),
                  Metric.infDist z (DFP.TwoPhaseOrbit.limitCircle Clim Glim) ∈ Set.Icc
                    (cLower * (orbit.state (k / 2)).ε)
                    (cUpper * (orbit.state (k / 2)).ε) := by
  let curve := DFP.TwoLeg.SlowCurve.ofAsymptotics
    p h h_pJet h_hJet h_invariant
  obtain ⟨ηSupport, hηSupport, hSupport⟩ := curve.supportInfDistUniformBounds
  obtain ⟨ηRadius, hηRadius, hRadiusPos⟩ := curve.interpolationRadius_pos
  let εbar := min ηSupport ηRadius
  have hεbarPos : 0 < εbar := lt_min hηSupport.1 hηRadius.1
  have hεbarLt : εbar < (1 / 4 : ℝ) :=
    (min_le_left _ _).trans_lt hηSupport.2
  refine ⟨εbar, ⟨hεbarPos, hεbarLt⟩, ?_⟩
  intro ε₀ hε₀
  dsimp only
  have hεSupport : ε₀ ∈ Set.Ioc 0 ηSupport :=
    ⟨hε₀.1, hε₀.2.trans (min_le_left _ _)⟩
  have hεRadius : ε₀ ∈ Set.Ioc 0 ηRadius :=
    ⟨hε₀.1, hε₀.2.trans (min_le_right _ _)⟩
  intro Clim hClim Glim hGlim hGlimTendsto
  have hClim' : Tendsto
      (fun j : ℕ ↦
        ((DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀).state j).center)
      atTop (nhds Clim) := by
    simpa only [curve, DFP.TwoLeg.SlowCurve.ofAsymptotics_shape,
      DFP.TwoLeg.SlowCurve.ofAsymptotics_high] using hClim
  have hGlimTendsto' : Tendsto
      (fun j : ℕ ↦
        ((DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀).state j).amplitude)
      atTop (nhds Glim) := by
    simpa only [curve, DFP.TwoLeg.SlowCurve.ofAsymptotics_shape,
      DFP.TwoLeg.SlowCurve.ofAsymptotics_high] using hGlimTendsto
  have hSupportData :=
    hSupport ε₀ hεSupport Clim hClim' Glim hGlim hGlimTendsto'
  have hRadiusData :=
    hRadiusPos ε₀ hεRadius Clim hClim' Glim hGlim hGlimTendsto'
  let orbit' := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
  have hBounds := hSupportData
    (fun k ↦ tsupport (orbit'.endpointBump Clim Glim k))
    (endpointBump_tsupport_subset_interpolationClosedBall orbit' Clim Glim hRadiusData)
  simpa only [orbit', curve, DFP.TwoLeg.SlowCurve.ofAsymptotics_shape,
    DFP.TwoLeg.SlowCurve.ofAsymptotics_high] using hBounds

end DFP.TwoPhaseOrbit
