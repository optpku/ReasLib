/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.CenterManifold.Trajectory
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.Interpolation.Affine

/-!
# Interpolation along a DFP center-manifold orbit

The trajectory estimates control the radial error and the gradient corrections
relative to a quadratic centered at the limiting center. For positive support
radii eventually comparable to the squared cycle scale, with pairwise disjoint
open support balls, the interpolation has the prescribed endpoint jets and
a globally half-Hölder Hessian. The module supplies these conditional estimates
for all sufficiently small positive initial scales on the invariant slow curve.
-/

public section

noncomputable section

open Filter
open scoped EuclideanSpace Topology

namespace ReasLib.Optimization.DFP.CenterManifold

/-- The joint slow-curve trajectory estimates give full χ interpolation regularity,
endpoint jets and bump bounds for positive, eventually quadratically comparable radii
with pairwise disjoint open endpoint balls. -/
theorem interpolateTrajectory {curve : DFP.TwoLeg.SlowCurve} {ε₀ G : ℝ}
    {C : EuclideanSpace ℝ (Fin 2)} {cR CR Ca : ℝ}
    (htrajectory : TrajectoryEstimates curve ε₀ G C cR CR Ca)
    (hG : 0 < G) (hcR : 0 < cR) (hCR : 0 < CR) (hCa : 0 < Ca)
    (ρ : ℕ → ℝ) (κLow κHigh : ℝ) (hκLow : 0 < κLow) (hκHigh : 0 < κHigh)
    (hρ : ∀ k, 0 < ρ k)
    (hradii : ∀ᶠ k in atTop,
      κLow * ((curve.orbit ε₀).state (k / 2)).ε ^ 2 ≤ ρ k ∧
      ρ k ≤ κHigh * ((curve.orbit ε₀).state (k / 2)).ε ^ 2)
    (hballs : Set.univ.PairwiseDisjoint
      (fun k ↦ Metric.ball ((curve.orbit ε₀).endpoint k) (ρ k))) :
    DFP.TwoPhaseOrbit.InterpolationEstimates (curve.orbit ε₀) C ρ κLow Ca := by
  let orbit := curve.orbit ε₀
  have horders : ∀ᶠ k in atTop,
      cR * (orbit.state (k / 2)).ε ≤ ‖orbit.endpoint k - C‖ - G ∧
      ‖orbit.endpoint k - C‖ - G ≤ CR * (orbit.state (k / 2)).ε ∧
      κLow * (orbit.state (k / 2)).ε ^ 2 ≤ ρ k ∧
      ρ k ≤ κHigh * (orbit.state (k / 2)).ε ^ 2 ∧
      ‖orbit.endpointCorrection C k‖ ≤ Ca * (orbit.state (k / 2)).ε ^ 3 := by
    filter_upwards [hradii] with k hk
    exact ⟨htrajectory.radialLower k, htrajectory.radialUpper k, hk.1, hk.2,
      htrajectory.correctionBound k⟩
  exact orbit.interpolateEndpoints C hG ρ cR CR κLow κHigh Ca hcR hCR hκLow hκHigh hCa
    htrajectory.scalePositive htrajectory.scaleLimit hρ horders hballs

/-- An invariant C⁷ slow curve obtained by the graph transform and Arzelà–Ascoli gives,
for every sufficiently small positive initialization, an exact recurrence with a
positive common amplitude and gradient-norm limit and a full circle cluster set.
For any positive radii eventually comparable to the squared flattened cycle scale
with pairwise disjoint open endpoint balls, the full explicit χ perturbation and
the quadratic objective centered at the limiting center are C² with globally
half-Hölder Hessians. The estimates also give exact jets at all endpoints and
eventual per-bump Hessian and coefficient bounds. -/
theorem conditionalInterpolation :
    ∃ curve : DFP.TwoLeg.SlowCurve,
      ContDiffAt ℝ 7 (fun ε ↦ (curve.shape ε, curve.high ε)) 0 ∧
      (curve.shape 0, curve.high 0) = (2, 1) ∧
      ∃ εbar ∈ Set.Ioo (0 : ℝ) (1 / 4), ∃ cR > 0, ∃ CR > 0, ∃ Ca > 0,
        ∀ ε₀ ∈ Set.Ioc 0 εbar, ∃ G > 0, ∃ C : EuclideanSpace ℝ (Fin 2),
          TrajectoryEstimates curve ε₀ G C cR CR Ca ∧
          ∀ (ρ : ℕ → ℝ) (κLow κHigh : ℝ), 0 < κLow → 0 < κHigh →
            (∀ k, 0 < ρ k) →
            (∀ᶠ k in atTop,
              κLow * ((curve.orbit ε₀).state (k / 2)).ε ^ 2 ≤ ρ k ∧
              ρ k ≤ κHigh * ((curve.orbit ε₀).state (k / 2)).ε ^ 2) →
            Set.univ.PairwiseDisjoint
              (fun k ↦ Metric.ball ((curve.orbit ε₀).endpoint k) (ρ k)) →
            DFP.TwoPhaseOrbit.InterpolationEstimates (curve.orbit ε₀) C ρ κLow Ca := by
  obtain ⟨curve, hsmooth, hbase, εbar, hεbar, cR, hcR, CR, hCR, Ca, hCa, hfamily⟩ :=
    existsTrajectoryFamily
  refine ⟨curve, hsmooth, hbase, εbar, hεbar, cR, hcR, CR, hCR, Ca, hCa, ?_⟩
  intro ε₀ hε₀
  obtain ⟨G, hG, C, htrajectory⟩ := hfamily ε₀ hε₀
  refine ⟨G, hG, C, htrajectory, ?_⟩
  intro ρ κLow κHigh hκLow hκHigh hρ hradii hballs
  exact interpolateTrajectory htrajectory hG hcR hCR hCa
    ρ κLow κHigh hκLow hκHigh hρ hradii hballs

end ReasLib.Optimization.DFP.CenterManifold
