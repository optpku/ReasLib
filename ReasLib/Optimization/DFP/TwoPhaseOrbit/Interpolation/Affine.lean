/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointCorrection
public import ReasLib.Optimization.DFP.Polar.AffineInterpolation

/-!
# Affine bump interpolation at DFP orbit endpoints

The endpoint objective adds a sum of localized affine corrections to a
centered quadratic. For disjoint endpoint balls and vanishing cycle scales,
eventual linear bounds on the radial excess, quadratic bounds on the ball
radii, and cubic bounds on the corrections give a twice continuously
differentiable objective with a globally half-Hölder Hessian.

At every endpoint the objective has the quadratic value, the prescribed
orbit gradient, and the identity Hessian. The same hypotheses give bounds
on the size, Lipschitz constants, and half-Hölder constants of the
individual bump Hessians.
-/

public section

noncomputable section

open Filter
open scoped BigOperators EuclideanSpace Topology

namespace DFP.TwoPhaseOrbit

open DFP.Polar

/-- The full explicit χ correction sum at the orbit endpoints, with the prescribed-gradient
corrections relative to `C` and the given radii. -/
def endpointPerturbation (orbit : DFP.TwoPhaseOrbit)
    (C : EuclideanSpace ℝ (Fin 2)) (ρ : ℕ → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  InterpolationSum.perturbation orbit.endpoint ρ (orbit.endpointCorrection C)

/-- The endpoint perturbation specializes the χ sum to the orbit endpoints, given radii,
and prescribed-gradient corrections. -/
theorem endpointPerturbation_def (orbit : DFP.TwoPhaseOrbit)
    (C : EuclideanSpace ℝ (Fin 2)) (ρ : ℕ → ℝ) :
    endpointPerturbation orbit C ρ =
      InterpolationSum.perturbation orbit.endpoint ρ (orbit.endpointCorrection C) := by
  rfl

/-- The quadratic centered at `C` plus the full endpoint correction sum. -/
def endpointObjective (orbit : DFP.TwoPhaseOrbit)
    (C : EuclideanSpace ℝ (Fin 2)) (ρ : ℕ → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  AffineInterpolation.shiftedObjective C (endpointPerturbation orbit C ρ)

/-- The endpoint objective is the shifted quadratic construction applied to the endpoint
perturbation with the same reference center. -/
theorem endpointObjective_def (orbit : DFP.TwoPhaseOrbit)
    (C : EuclideanSpace ℝ (Fin 2)) (ρ : ℕ → ℝ) :
    endpointObjective orbit C ρ =
      AffineInterpolation.shiftedObjective C (endpointPerturbation orbit C ρ) := by
  rfl

/-- At every point the objective is the centered quadratic plus the full perturbation,
including the early bumps. -/
theorem endpointObjective_apply (orbit : DFP.TwoPhaseOrbit)
    (C : EuclideanSpace ℝ (Fin 2)) (ρ : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    endpointObjective orbit C ρ x = (1 / 2 : ℝ) * ‖x - C‖ ^ 2 +
      endpointPerturbation orbit C ρ x := by
  rw [endpointObjective_def, AffineInterpolation.shiftedObjective_apply]

/-- For positive radii and pairwise disjoint open endpoint balls, the perturbation is the
infinite sum of explicit χ bumps with coefficients `gₖ − (xₖ − C)`. -/
theorem endpointPerturbation_eq_tsum (orbit : DFP.TwoPhaseOrbit)
    (C : EuclideanSpace ℝ (Fin 2)) (ρ : ℕ → ℝ) (hρ : ∀ k, 0 < ρ k)
    (hballs : Set.univ.PairwiseDisjoint (fun k ↦ Metric.ball (orbit.endpoint k) (ρ k)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    endpointPerturbation orbit C ρ x = ∑' k,
      ExplicitCutoff.chi ((ρ k)⁻¹ • (x - orbit.endpoint k)) *
        inner ℝ (orbit.endpointGradient k - (orbit.endpoint k - C))
          (x - orbit.endpoint k) := by
  rw [endpointPerturbation_def,
    AffineInterpolation.perturbation_eq_tsum_of_disjoint _ _ _ hρ hballs]
  apply tsum_congr
  intro k
  rw [InterpolationSum.bump_apply, DFP.TwoPhaseOrbit.endpointCorrection_def]

/-- Joint regularity, exact endpoint jets and eventual derivative bounds for the full
χ endpoint perturbation and its centered quadratic objective. -/
structure InterpolationEstimates (orbit : DFP.TwoPhaseOrbit)
    (C : EuclideanSpace ℝ (Fin 2)) (ρ : ℕ → ℝ) (κ Ca : ℝ) : Prop where
  /-- The full χ perturbation is C². -/
  perturbationC2 : ContDiff ℝ 2 (endpointPerturbation orbit C ρ)
  /-- The shifted quadratic objective is C². -/
  objectiveC2 : ContDiff ℝ 2 (endpointObjective orbit C ρ)
  /-- One positive global constant bounds the half-Hölder Hessians of both the full
  perturbation and the objective. -/
  hessianHolder : ∃ H : ℝ, 0 < H ∧
    (∀ x y, ‖hessian (endpointPerturbation orbit C ρ) x -
      hessian (endpointPerturbation orbit C ρ) y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ)) ∧
    (∀ x y, ‖hessian (endpointObjective orbit C ρ) x -
      hessian (endpointObjective orbit C ρ) y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ))
  /-- Every endpoint has perturbation jet `(0,aₖ,0)`, including the early endpoints. -/
  perturbationJets : ∀ k, endpointPerturbation orbit C ρ (orbit.endpoint k) = 0 ∧
    gradient (endpointPerturbation orbit C ρ) (orbit.endpoint k) =
      orbit.endpointCorrection C k ∧
    hessian (endpointPerturbation orbit C ρ) (orbit.endpoint k) = 0
  /-- At each endpoint the objective has the quadratic value, prescribed gradient
  and identity Hessian. -/
  objectiveJets : ∀ k, endpointObjective orbit C ρ (orbit.endpoint k) =
      (1 / 2 : ℝ) * ‖orbit.endpoint k - C‖ ^ 2 ∧
    gradient (endpointObjective orbit C ρ) (orbit.endpoint k) = orbit.endpointGradient k ∧
    hessian (endpointObjective orbit C ρ) (orbit.endpoint k) = 1
  /-- A single nonnegative constant bounds the eventual bump Hessians with O(ε) size,
  O(ε⁻¹) Lipschitz constants and uniform half-Hölder constants. The scaled
  coefficient `‖aₖ‖ρₖ^(-3/2)` is also eventually bounded. -/
  bumpOrders : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop,
    (∀ x, ‖hessian (InterpolationSum.bump orbit.endpoint ρ
      (orbit.endpointCorrection C) k) x‖ ≤
        K * (Ca / κ) * (orbit.state (k / 2)).ε) ∧
    (∀ x y, ‖hessian (InterpolationSum.bump orbit.endpoint ρ
      (orbit.endpointCorrection C) k) x -
      hessian (InterpolationSum.bump orbit.endpoint ρ
        (orbit.endpointCorrection C) k) y‖ ≤
        K * (Ca / κ ^ 2) * ((orbit.state (k / 2)).ε)⁻¹ * ‖x - y‖) ∧
    (∀ x y, ‖hessian (InterpolationSum.bump orbit.endpoint ρ
      (orbit.endpointCorrection C) k) x -
      hessian (InterpolationSum.bump orbit.endpoint ρ
        (orbit.endpointCorrection C) k) y‖ ≤
        K * (Ca * κ ^ (-3 / 2 : ℝ)) * ‖x - y‖ ^ (1 / 2 : ℝ)) ∧
    ‖orbit.endpointCorrection C k‖ * (ρ k) ^ (-3 / 2 : ℝ) ≤
      Ca * κ ^ (-3 / 2 : ℝ)

/-- Positive, vanishing cycle scales, eventual linear radial, quadratic radius and cubic
correction bounds, and pairwise disjoint open endpoint balls give C² interpolation with
half-Hölder Hessians, exact endpoint jets and eventual bump bounds. -/
theorem interpolateEndpoints (orbit : DFP.TwoPhaseOrbit)
    (C : EuclideanSpace ℝ (Fin 2)) {G : ℝ} (hG : 0 < G)
    (ρ : ℕ → ℝ) (cR CR κLow κHigh Ca : ℝ)
    (hcR : 0 < cR) (hCR : 0 < CR) (hκLow : 0 < κLow) (hκHigh : 0 < κHigh)
    (hCa : 0 < Ca)
    (hscalePositive : ∀ k, 0 < (orbit.state (k / 2)).ε)
    (hscaleLimit : Tendsto (fun k ↦ (orbit.state (k / 2)).ε) atTop (𝓝 0))
    (hρ : ∀ k, 0 < ρ k)
    (horders : ∀ᶠ k in atTop,
      cR * (orbit.state (k / 2)).ε ≤ ‖orbit.endpoint k - C‖ - G ∧
      ‖orbit.endpoint k - C‖ - G ≤ CR * (orbit.state (k / 2)).ε ∧
      κLow * (orbit.state (k / 2)).ε ^ 2 ≤ ρ k ∧
      ρ k ≤ κHigh * (orbit.state (k / 2)).ε ^ 2 ∧
      ‖orbit.endpointCorrection C k‖ ≤ Ca * (orbit.state (k / 2)).ε ^ 3)
    (hballs : Set.univ.PairwiseDisjoint (fun k ↦ Metric.ball (orbit.endpoint k) (ρ k))) :
    InterpolationEstimates orbit C ρ κLow Ca := by
  obtain ⟨hsmooth, hobjective, hholder, hjets, hobjjets⟩ :=
    AffineInterpolation.interpolateCircle_of_eventualBounds C hG
      orbit.endpoint ρ (orbit.endpointCorrection C) (fun k ↦ (orbit.state (k / 2)).ε)
      cR CR κLow κHigh Ca hcR hCR hκLow hκHigh hCa
      hscalePositive hscaleLimit hρ horders hballs
  have hcoefficientOrders : ∀ᶠ k in atTop,
      κLow * (orbit.state (k / 2)).ε ^ 2 ≤ ρ k ∧
      ‖orbit.endpointCorrection C k‖ ≤ Ca * (orbit.state (k / 2)).ε ^ 3 := by
    filter_upwards [horders] with k hk
    exact ⟨hk.2.2.1, hk.2.2.2.2⟩
  have hbump := AffineInterpolation.bump_hessian_orders_of_eventualBounds
    orbit.endpoint ρ (orbit.endpointCorrection C) (fun k ↦ (orbit.state (k / 2)).ε)
    hκLow hCa.le hscalePositive hcoefficientOrders
  constructor
  · exact hsmooth
  · exact hobjective
  · exact hholder
  · exact hjets
  · intro k
    obtain ⟨hvalue, hgradient, hhessian⟩ := hobjjets k
    rw [correctedEndpointGradient] at hgradient
    exact ⟨hvalue, hgradient, hhessian⟩
  · exact hbump

end DFP.TwoPhaseOrbit
