/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Thickening
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionParameters

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localization for corrected LALM steps

If the regularity region contains the closed thickening of a set by the
corrected displacement radius, both segments of a corrected step from that
set stay in the region whenever the base step satisfies its radius bound.

The deterministic localization set imposes bounds on the objective and the
constraint norm. This file defines the initial potential bound, the objective
threshold derived from it, and the lower bound for the corrected Lyapunov
potential.
-/

public section

namespace LALM.Correction

open scoped NNReal

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- The corrected localization radius `χᶜᵒʳ * Δ` is the displacement factor times the step radius. -/
@[expose] noncomputable def localizationRadius (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) : ℝ :=
  displacementFactor h params.delta * params.delta

/-- The corrected localization radius is the displacement factor times the step radius. -/
theorem localizationRadius_def (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) :
    localizationRadius h params = displacementFactor h params.delta * params.delta := by
  -- Expose the two factors stored by the localization-radius definition.
  rfl

/-- If the closed thickening of `X` by the corrected displacement radius lies in the
regularity region, then both update segments from a point of `X` stay in that region
for every base step of norm at most `delta`. -/
theorem isAdmissible_of_cthickening_subset (h : EqualityConstrained.Regularity f c)
    (delta : ℝ≥0) (X : Set (EuclideanSpace ℝ (Fin n)))
    (x p : EuclideanSpace ℝ (Fin n))
    (h_thickening : Metric.cthickening (displacementFactor h (delta : ℝ) * (delta : ℝ)) X ⊆
      h.region)
    (hx : x ∈ X) (hp : ‖p‖ ≤ (delta : ℝ)) : IsAdmissible h x p := by
  have hstepConstantNonneg : 0 ≤ stepConstant h := by
    rw [stepConstant_def]
    positivity
  have hdeltaNonneg : (0 : ℝ) ≤ delta := NNReal.coe_nonneg _
  have hbaseDistance :
      dist x (trialPoint x p) ≤ displacementFactor h (delta : ℝ) * (delta : ℝ) := by
    calc
      dist x (trialPoint x p) = dist (trialPoint x p) x := dist_comm _ _
      _ = ‖p‖ := by
        rw [dist_eq_norm, trialPoint_def, add_sub_cancel_left]
      _ ≤ delta := hp
      _ ≤ displacementFactor h (delta : ℝ) * (delta : ℝ) := by
        rw [displacementFactor_def]
        nlinarith [mul_nonneg hstepConstantNonneg (sq_nonneg (delta : ℝ))]
  -- The base segment remains in the corrected thickening of its left endpoint.
  have hbaseSegment : segment ℝ x (trialPoint x p) ⊆ h.region := by
    intro y hy
    apply h_thickening
    apply Metric.mem_cthickening_of_dist_le y x _ X hx
    exact (Metric.mem_closedBall.mp
      (segment_subset_closedBall_left x (trialPoint x p) hy)).trans hbaseDistance
  have hcorrection := norm_step_le_of_baseSegment h x p hbaseSegment
  have hpSq : ‖p‖ ^ 2 ≤ (delta : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hdeltaNonneg).2 hp
  have htotalDistance :
      dist (trialPoint x p) (nextPoint c x p) + dist (trialPoint x p) x ≤
        displacementFactor h (delta : ℝ) * (delta : ℝ) := by
    calc
      dist (trialPoint x p) (nextPoint c x p) + dist (trialPoint x p) x =
          ‖step c x p‖ + ‖p‖ := by
        rw [dist_comm (trialPoint x p) (nextPoint c x p), dist_eq_norm,
          nextPoint_def, add_sub_cancel_left, dist_eq_norm, trialPoint_def,
          add_sub_cancel_left]
      _ ≤ stepConstant h * ‖p‖ ^ 2 + ‖p‖ :=
        add_le_add hcorrection (le_refl _)
      _ ≤ stepConstant h * delta ^ 2 + delta := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hpSq hstepConstantNonneg) hp
      _ = displacementFactor h (delta : ℝ) * (delta : ℝ) := by
        rw [displacementFactor_def]
        ring
  -- Transfer the correction segment back to the same thickening center.
  have hcorrectionSegment :
      segment ℝ (trialPoint x p) (nextPoint c x p) ⊆ h.region := by
    intro y hy
    apply h_thickening
    apply Metric.mem_cthickening_of_dist_le y x _ X hx
    have hyTrial :
        dist y (trialPoint x p) ≤ dist (trialPoint x p) (nextPoint c x p) :=
      Metric.mem_closedBall.mp
        (segment_subset_closedBall_left (trialPoint x p) (nextPoint c x p) hy)
    calc
      dist y x ≤ dist y (trialPoint x p) + dist (trialPoint x p) x :=
        dist_triangle _ _ _
      _ ≤ dist (trialPoint x p) (nextPoint c x p) +
          dist (trialPoint x p) x := add_le_add hyTrial (le_refl _)
      _ ≤ displacementFactor h (delta : ℝ) * (delta : ℝ) := htotalDistance
  exact ⟨hbaseSegment, hcorrectionSegment⟩

/-- The corrected initial-potential bound `Φ̄₁ᶜᵒʳ` adds three terms to the initial objective:
the gradient bound times the localization radius, four times the squared multiplier bound
divided by the penalty parameter, and the multiplier-primal constant times the squared step
radius divided by the penalty parameter. -/
@[expose] noncomputable def initialPotentialBound (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) : ℝ :=
  f x₀ + h.gradientBound * displacementFactor h params.delta * params.delta +
    4 * params.multiplierBound ^ 2 / params.rho +
    (multiplierPrimalConstant h params.delta params.beta params.rho
      params.multiplierBound / params.rho) * params.delta ^ 2

/-- The corrected initial-potential bound expands into the initial objective, the
displacement-scaled gradient contribution, and the two penalty-scaled multiplier terms. -/
theorem initialPotentialBound_def (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) :
    initialPotentialBound h params =
      f x₀ + h.gradientBound * displacementFactor h params.delta * params.delta +
        4 * params.multiplierBound ^ 2 / params.rho +
        (multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * params.delta ^ 2 := by
  -- Unfold the corrected initial-potential constant.
  rfl

/-- The corrected deterministic objective threshold `Hdetᶜᵒʳ` adds the squared multiplier
bound divided by twice the penalty parameter to the initial-potential bound. -/
@[expose] noncomputable def deterministicObjectiveBound
    (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) : ℝ :=
  initialPotentialBound h params + params.multiplierBound ^ 2 / (2 * params.rho)

/-- The deterministic objective threshold equals the initial-potential bound plus the
squared multiplier bound divided by twice the penalty parameter. -/
theorem deterministicObjectiveBound_def
    (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) :
    deterministicObjectiveBound h params =
      initialPotentialBound h params + params.multiplierBound ^ 2 / (2 * params.rho) := by
  -- Expose the objective threshold as the initial potential plus its correction.
  rfl

/-- The corrected deterministic localization set bounds the objective by its deterministic
threshold and the constraint norm by twice the multiplier bound divided by the penalty parameter. -/
@[expose] def deterministicSublevel (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | f x ≤ deterministicObjectiveBound h params ∧
    ‖c x‖ ≤ 2 * params.multiplierBound / params.rho}

/-- Membership in the corrected deterministic localization set is the
conjunction of its objective and feasibility bounds. -/
theorem mem_deterministicSublevel (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ deterministicSublevel h params ↔
      f x ≤ deterministicObjectiveBound h params ∧
        ‖c x‖ ≤ 2 * params.multiplierBound / params.rho := by
  rfl

/-- The corrected region condition requires the closed thickening of the deterministic
sublevel by the corrected localization radius to lie in the regularity region. -/
@[expose] def DeterministicRegionCondition (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) : Prop :=
  Metric.cthickening (localizationRadius h params) (deterministicSublevel h params) ⊆
    h.region

/-- The corrected region condition is equivalent to containment of the closed thickening
of the deterministic sublevel, at the corrected localization radius, in the regularity region. -/
theorem deterministicRegionCondition_iff
    (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) :
    DeterministicRegionCondition h params ↔
      Metric.cthickening (localizationRadius h params)
        (deterministicSublevel h params) ⊆ h.region := by
  -- Unfold the region condition to its closed-thickening containment.
  rfl

/-- The lower bound for corrected deterministic and stochastic Lyapunov analyses
subtracts the squared multiplier bound divided by twice the penalty parameter from the
objective lower bound. -/
@[expose] noncomputable def lyapunovLowerBound (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) : ℝ :=
  h.objectiveLower - params.multiplierBound ^ 2 / (2 * params.rho)

/-- The objective lower bound is reduced by the squared multiplier bound divided by
twice the penalty parameter in the corrected Lyapunov lower bound. -/
theorem lyapunovLowerBound_def (h : EqualityConstrained.Regularity f c)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    (params : Parameters h x₀ multiplier₀) :
    lyapunovLowerBound h params =
      h.objectiveLower - params.multiplierBound ^ 2 / (2 * params.rho) := by
  -- Expose the objective lower bound and multiplier correction.
  rfl

end LALM.Correction

end
