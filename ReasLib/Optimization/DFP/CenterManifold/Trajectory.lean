/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.CenterManifold.OrbitGeometry

/-!
# Trajectories initialized on the DFP slow curve

A single invariant `C⁷` curve yields exact two-stage DFP cycles for all
sufficiently small positive initial scales. The cycle centers converge,
and the cycle amplitudes and endpoint gradient norms tend to the same
positive limit. The endpoints accumulate on the circle given by that
center and radius. The estimates quantify the radial excess, the cubic
gradient correction, and the leading step lengths in both phases.
-/

public section

noncomputable section

open Filter
open scoped Asymptotics EuclideanSpace Matrix Topology

namespace DFP.TwoLeg.SlowCurve

/-- The two-phase orbit initialized on the slow curve at scale `ε₀`. -/
def orbit (curve : DFP.TwoLeg.SlowCurve) (ε₀ : ℝ) : DFP.TwoPhaseOrbit :=
  DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀

/-- The orbit of a slow curve is the canonical orbit for its shape and high functions
at the same initial scale. -/
theorem orbit_def (curve : DFP.TwoLeg.SlowCurve) (ε₀ : ℝ) :
    curve.orbit ε₀ = DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀ := by
  rfl

/-- The initialized point and gradient are both `(1, p(ε₀) ε₀²)`, and the
initial metric is `diag(h(ε₀) p(ε₀) ε₀⁴, h(ε₀))`. -/
theorem orbitInitialization (curve : DFP.TwoLeg.SlowCurve) (ε₀ : ℝ) :
    ((curve.orbit ε₀).state 0).point =
        WithLp.toLp 2 ![(1 : ℝ), curve.shape ε₀ * ε₀ ^ 2] ∧
      ((curve.orbit ε₀).state 0).gradient =
        WithLp.toLp 2 ![(1 : ℝ), curve.shape ε₀ * ε₀ ^ 2] ∧
      ((curve.orbit ε₀).state 0).metric =
        Matrix.diagonal ![curve.high ε₀ * curve.shape ε₀ * ε₀ ^ 4, curve.high ε₀] := by
  rw [orbit_def, DFP.TwoPhaseOrbit.ofSlowCurve_zero]
  exact _root_.ReasLib.Optimization.DFP.CenterManifold.prescribedInitialization
    curve.shape curve.high ε₀

end DFP.TwoLeg.SlowCurve

namespace ReasLib.Optimization.DFP.CenterManifold

/-- Joint estimates for a slow-curve orbit with common amplitude and gradient-norm limit `G`
and limiting center `C`. -/
structure TrajectoryEstimates (curve : DFP.TwoLeg.SlowCurve) (ε₀ G : ℝ)
    (C : EuclideanSpace ℝ (Fin 2)) (cR CR Ca : ℝ) : Prop where
  /-- The point, gradient and diagonal metric are initialized on the same curve
  at the same initial scale. -/
  initialization :
    ((curve.orbit ε₀).state 0).point =
        WithLp.toLp 2 ![(1 : ℝ), curve.shape ε₀ * ε₀ ^ 2] ∧
      ((curve.orbit ε₀).state 0).gradient =
        WithLp.toLp 2 ![(1 : ℝ), curve.shape ε₀ * ε₀ ^ 2] ∧
      ((curve.orbit ε₀).state 0).metric =
        Matrix.diagonal ![curve.high ε₀ * curve.shape ε₀ * ε₀ ^ 4, curve.high ε₀]
  /-- Every cycle is the exact positive-definite two-stage spectral recurrence. -/
  exactCycles : ∀ j, DFP.TwoPhaseOrbit.State.ExactCycle ((curve.orbit ε₀).state j)
  /-- The cycle amplitudes tend to `G`. -/
  amplitudeLimit : Tendsto (fun j ↦ ((curve.orbit ε₀).state j).amplitude)
    atTop (𝓝 G)
  /-- The prescribed gradient norms in both phases tend to the same `G`. -/
  gradientNormLimit : Tendsto (fun k ↦ ‖(curve.orbit ε₀).endpointGradient k‖)
    atTop (𝓝 G)
  /-- The cycle centers tend to `C`. -/
  centerLimit : Tendsto (fun j ↦ ((curve.orbit ε₀).state j).center)
    atTop (𝓝 C)
  /-- Every flattened cycle scale is positive. -/
  scalePositive : ∀ k, 0 < ((curve.orbit ε₀).state (k / 2)).ε
  /-- The flattened cycle scale tends to zero. -/
  scaleLimit : Tendsto (fun k ↦ ((curve.orbit ε₀).state (k / 2)).ε)
    atTop (𝓝 0)
  /-- The full endpoint cluster set is the circle with center `C` and radius `G`. -/
  clusterSet : {z : EuclideanSpace ℝ (Fin 2) |
      MapClusterPt z atTop (curve.orbit ε₀).endpoint} =
    DFP.TwoPhaseOrbit.limitCircle C G
  /-- The radial excess is bounded below by `cR` times the flattened cycle scale. -/
  radialLower : ∀ k, cR * ((curve.orbit ε₀).state (k / 2)).ε ≤
    ‖(curve.orbit ε₀).endpoint k - C‖ - G
  /-- The radial excess has a uniform linear upper bound
  in the flattened cycle scale. -/
  radialUpper : ∀ k, ‖(curve.orbit ε₀).endpoint k - C‖ - G ≤
    CR * ((curve.orbit ε₀).state (k / 2)).ε
  /-- The correction to the centered quadratic gradient is uniformly cubic
  in the flattened cycle scale. -/
  correctionBound : ∀ k, ‖(curve.orbit ε₀).endpointCorrection C k‖ ≤
    Ca * ((curve.orbit ε₀).state (k / 2)).ε ^ 3
  /-- The first endpoint displacement has leading norm `2Gⱼεⱼ²`. -/
  firstStep : (fun j ↦ ‖(curve.orbit ε₀).endpoint (2 * j + 1) -
      (curve.orbit ε₀).endpoint (2 * j)‖) ~[atTop]
    (fun j ↦ 2 * ((curve.orbit ε₀).state j).amplitude *
      ((curve.orbit ε₀).state j).ε ^ 2)
  /-- The second endpoint displacement has leading norm `Gⱼεⱼ²`. -/
  secondStep : (fun j ↦ ‖(curve.orbit ε₀).endpoint (2 * j + 2) -
      (curve.orbit ε₀).endpoint (2 * j + 1)‖) ~[atTop]
    (fun j ↦ ((curve.orbit ε₀).state j).amplitude *
      ((curve.orbit ε₀).state j).ε ^ 2)

/-- A single invariant C⁷ slow curve and a common initialization threshold give joint
exact recurrence, limit, circle, radial, correction and step estimates for every
positive initial scale at or below that threshold. -/
theorem existsTrajectoryFamily :
    ∃ curve : DFP.TwoLeg.SlowCurve,
      ContDiffAt ℝ 7 (fun ε ↦ (curve.shape ε, curve.high ε)) 0 ∧
      (curve.shape 0, curve.high 0) = (2, 1) ∧
      ∃ εbar ∈ Set.Ioo (0 : ℝ) (1 / 4), ∃ cR > 0, ∃ CR > 0, ∃ Ca > 0,
        ∀ ε₀ ∈ Set.Ioc 0 εbar, ∃ G > 0, ∃ C : EuclideanSpace ℝ (Fin 2),
          TrajectoryEstimates curve ε₀ G C cR CR Ca := by
  obtain ⟨curve, hsmooth, hbase, _⟩ := existsSourceSlowCurve
  obtain ⟨ηGeometry, hηGeometry, cR, hcR, CR, hCR, Ca, hCa, hgeometry⟩ :=
    slowCurveRadialCoefficientBounds curve
  obtain ⟨ηExact, hηExact, hexact⟩ := DFP.TwoPhaseOrbit.ofSlowCurveExact
    curve.shape curve.high curve.isInvariant curve.shapeRemainder curve.highRemainder
    ηGeometry hηGeometry
  obtain ⟨ηGradient, hηGradient, hgradient⟩ := slowCurveFullGradientLimit curve
  obtain ⟨ηStep, hηStep, hstep⟩ := slowCurveStepAsymptotics curve
  let εbar := min ηExact (min ηGradient ηStep)
  have hεbarPos : 0 < εbar := lt_min hηExact.1 (lt_min hηGradient.1 hηStep.1)
  have hεbarLt : εbar < 1 / 4 :=
    ((min_le_left _ _).trans hηExact.2).trans_lt hηGeometry.2
  refine ⟨curve, hsmooth, hbase, εbar, ⟨hεbarPos, hεbarLt⟩,
    cR, hcR, CR, hCR, Ca, hCa, ?_⟩
  intro ε₀ hε₀
  have hsmall : ε₀ ≤ ηExact ∧ ε₀ ≤ ηGradient ∧ ε₀ ≤ ηStep := by
    simpa only [εbar, le_min_iff] using hε₀.2
  have hεExact : ε₀ ∈ Set.Ioc 0 ηExact := ⟨hε₀.1, hsmall.1⟩
  have hεGeometry : ε₀ ∈ Set.Ioc 0 ηGeometry := ⟨hε₀.1, hsmall.1.trans hηExact.2⟩
  have hεGradient : ε₀ ∈ Set.Ioc 0 ηGradient := ⟨hε₀.1, hsmall.2.1⟩
  have hεStep : ε₀ ∈ Set.Ioc 0 ηStep := ⟨hε₀.1, hsmall.2.2⟩
  obtain ⟨G, hG, C, hamplitude, hcenter, hscale, hcluster, horders⟩ :=
    hgeometry ε₀ hεGeometry
  obtain ⟨hfirst, hsecond⟩ := hstep ε₀ hεStep
  have hfirstEndpoint : (fun j ↦ ‖(curve.orbit ε₀).endpoint (2 * j + 1) -
      (curve.orbit ε₀).endpoint (2 * j)‖) =
      (fun j ↦ ‖((curve.orbit ε₀).state j).firstDisplacement‖) := by
    funext j
    rw [(endpointDisplacements (curve.orbit ε₀) j).1]
  have hsecondEndpoint : (fun j ↦ ‖(curve.orbit ε₀).endpoint (2 * j + 2) -
      (curve.orbit ε₀).endpoint (2 * j + 1)‖) =
      (fun j ↦ ‖((curve.orbit ε₀).state j).secondDisplacement‖) := by
    funext j
    rw [(endpointDisplacements (curve.orbit ε₀) j).2]
  refine ⟨G, hG, C, ?_⟩
  constructor
  · exact DFP.TwoLeg.SlowCurve.orbitInitialization curve ε₀
  · simpa only [DFP.TwoLeg.SlowCurve.orbit_def] using hexact ε₀ hεExact
  · exact hamplitude
  · exact hgradient ε₀ hεGradient G hG hamplitude
  · exact hcenter
  · exact fun k ↦ (horders k).1
  · exact hscale
  · exact hcluster
  · exact fun k ↦ (horders k).2.1
  · exact fun k ↦ (horders k).2.2.1
  · exact fun k ↦ (horders k).2.2.2
  · rw [hfirstEndpoint]
    exact hfirst
  · rw [hsecondEndpoint]
    exact hsecond

end ReasLib.Optimization.DFP.CenterManifold
