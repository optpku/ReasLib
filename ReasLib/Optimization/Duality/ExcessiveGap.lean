/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.CoeSort
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import ReasLib.Analysis.Convex.RegularizedMax

import ReasLib.Analysis.Calculus.Gradient.Estimates
import Mathlib.Tactic.Linarith

/-!
# The excessive-gap condition with one smoothing parameter

With the first smoothing parameter set to zero, the excessive-gap
condition compares the smoothed primal objective with the unsmoothed dual
objective. The initialization bound uses the Lipschitz constant of the
dual gradient as the smoothing parameter. Under the base-point value
and gradient identities and the penalty-corrected upper model, maximizing
the dual's lower quadratic model over the feasible set produces a dual
point that satisfies the condition with the base primal point.
-/

public section

universe u v

variable {X : Type u} {U : Type v}
variable {Q₁ : Set X} {Q₂ : Set U}

/-- A feasible pair `(xBar, uBar)` satisfies the excessive-gap condition with
`μ₁ = 0` when the smoothed primal value `fμ₂ xBar` is at most the unsmoothed
dual value `φ uBar`. -/
abbrev satisfiesExcessiveGapConditionWithMu1Zero
    (fμ₂ : Q₁ → ℝ) (φ : Q₂ → ℝ) (xBar : Q₁) (uBar : Q₂) : Prop :=
  fμ₂ xBar ≤ φ uBar

/-- A feasible pair satisfies the excessive-gap condition with `μ₁ = 0` exactly
when its smoothed primal value `fμ₂ xBar` is at most its unsmoothed dual value
`φ uBar`. -/
theorem satisfiesExcessiveGapConditionWithMu1Zero_iff
    (fμ₂ : Q₁ → ℝ) (φ : Q₂ → ℝ) (xBar : Q₁) (uBar : Q₂) :
    satisfiesExcessiveGapConditionWithMu1Zero fμ₂ φ xBar uBar ↔
      fμ₂ xBar ≤ φ uBar := by
  -- Unfolding the abbreviation turns the statement into a reflexive equivalence.
  rfl

namespace ReasLib.Optimization.Duality

noncomputable section

open scoped Gradient

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- The penalized maximand at `x₀ u₀` is bounded above by the quadratic model of
`φ` at `u₀` minus the primal offset `hatf (x₀ u₀)` under the value and gradient
identities and the penalty-corrected upper bound for `-hatφ`. -/
private lemma smoothed_primal_maximand_le_base_quadratic_model
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) {Q₂ : Set E₂}
    {φ hatφ : E₂ → ℝ} {hatf : E₁ → ℝ} {d₂ : E₂ → ℝ}
    {x₀ : E₂ → E₁} {u₀ : E₂} {L₂φ : NNReal}
    (hφ_eq :
      φ u₀ = -hatφ u₀ + A (x₀ u₀) u₀ + hatf (x₀ u₀))
    (hgradφ_eq :
      gradientWithin φ Q₂ u₀ =
        (InnerProductSpace.toDual ℝ E₂).symm (A (x₀ u₀)) - gradientWithin hatφ Q₂ u₀)
    (hhatφ_model :
      ∀ ⦃u : E₂⦄, u ∈ Q₂ →
        -hatφ u ≤
          -hatφ u₀ - inner ℝ (gradientWithin hatφ Q₂ u₀) (u - u₀) +
            (L₂φ : ℝ) * d₂ u -
            ((L₂φ : ℝ) / 2) * ‖u - u₀‖ ^ (2 : ℕ))
    {u : E₂} (hu : u ∈ Q₂) :
    smoothedPrimalObjectiveMaximand A hatφ d₂ (L₂φ : ℝ) (x₀ u₀) u ≤
      φ u₀ + inner ℝ (gradientWithin φ Q₂ u₀) (u - u₀) -
        ((L₂φ : ℝ) / 2) * ‖u - u₀‖ ^ (2 : ℕ) - hatf (x₀ u₀) := by
  have hA_split :
      A (x₀ u₀) u = A (x₀ u₀) u₀ + A (x₀ u₀) (u - u₀) := by
    calc
      A (x₀ u₀) u = A (x₀ u₀) (u₀ + (u - u₀)) := by simp
      _ = A (x₀ u₀) u₀ + A (x₀ u₀) (u - u₀) := by rw [map_add]
  have hA_inner :
      A (x₀ u₀) (u - u₀) =
        inner ℝ ((InnerProductSpace.toDual ℝ E₂).symm (A (x₀ u₀))) (u - u₀) := by
    rw [InnerProductSpace.toDual_symm_apply]
  have hgrad_rewrite :
      inner ℝ ((InnerProductSpace.toDual ℝ E₂).symm (A (x₀ u₀))) (u - u₀) -
          inner ℝ (gradientWithin hatφ Q₂ u₀) (u - u₀) =
        inner ℝ (gradientWithin φ Q₂ u₀) (u - u₀) := by
    calc
      inner ℝ ((InnerProductSpace.toDual ℝ E₂).symm (A (x₀ u₀))) (u - u₀) -
          inner ℝ (gradientWithin hatφ Q₂ u₀) (u - u₀) =
        inner ℝ
          (((InnerProductSpace.toDual ℝ E₂).symm (A (x₀ u₀))) -
            gradientWithin hatφ Q₂ u₀)
          (u - u₀) := by
            rw [inner_sub_left]
      _ = inner ℝ (gradientWithin φ Q₂ u₀) (u - u₀) := by
            rw [← hgradφ_eq]
  have hstep :
      smoothedPrimalObjectiveMaximand A hatφ d₂ (L₂φ : ℝ) (x₀ u₀) u ≤
        -hatφ u₀ + A (x₀ u₀) u₀ +
          (A (x₀ u₀) (u - u₀) -
            inner ℝ (gradientWithin hatφ Q₂ u₀) (u - u₀)) -
          ((L₂φ : ℝ) / 2) * ‖u - u₀‖ ^ (2 : ℕ) := by
    -- Expand the owner maximand and insert the penalty-corrected model for `-hatφ`.
    rw [smoothedPrimalObjectiveMaximand]
    linarith [hhatφ_model hu, hA_split]
  calc
    smoothedPrimalObjectiveMaximand A hatφ d₂ (L₂φ : ℝ) (x₀ u₀) u ≤
        -hatφ u₀ + A (x₀ u₀) u₀ +
          (A (x₀ u₀) (u - u₀) -
            inner ℝ (gradientWithin hatφ Q₂ u₀) (u - u₀)) -
          ((L₂φ : ℝ) / 2) * ‖u - u₀‖ ^ (2 : ℕ) := hstep
    _ = -hatφ u₀ + A (x₀ u₀) u₀ +
          (inner ℝ ((InnerProductSpace.toDual ℝ E₂).symm (A (x₀ u₀))) (u - u₀) -
            inner ℝ (gradientWithin hatφ Q₂ u₀) (u - u₀)) -
          ((L₂φ : ℝ) / 2) * ‖u - u₀‖ ^ (2 : ℕ) := by
          rw [hA_inner]
    _ = -hatφ u₀ + A (x₀ u₀) u₀ +
          inner ℝ (gradientWithin φ Q₂ u₀) (u - u₀) -
          ((L₂φ : ℝ) / 2) * ‖u - u₀‖ ^ (2 : ℕ) := by
          rw [hgrad_rewrite]
    _ = φ u₀ + inner ℝ (gradientWithin φ Q₂ u₀) (u - u₀) -
          ((L₂φ : ℝ) / 2) * ‖u - u₀‖ ^ (2 : ℕ) - hatf (x₀ u₀) := by
          linarith [hφ_eq]

/-- Under the value and gradient identities and the penalty-corrected upper bound
for `-hatφ`, the smoothed primal objective at `x₀ u₀` is bounded by the quadratic
model of `φ` at its selected maximizer `V u₀`. -/
private lemma smoothed_primal_objective_le_quadratic_model_at_V
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) {Q₂ : Set E₂}
    {φ hatφ : E₂ → ℝ} {hatf : E₁ → ℝ} {d₂ : E₂ → ℝ}
    {x₀ : E₂ → E₁} {V : E₂ → E₂} {u₀ : E₂} {L₂φ : NNReal}
    (hu₀ : u₀ ∈ Q₂)
    (hV_max :
      IsMaxOn
        (fun u ↦
          φ u₀ +
            inner ℝ (gradientWithin φ Q₂ u₀) (u - u₀) -
              ((L₂φ : ℝ) / 2) * ‖u - u₀‖ ^ (2 : ℕ))
        Q₂
        (V u₀))
    (hφ_eq :
      φ u₀ = -hatφ u₀ + A (x₀ u₀) u₀ + hatf (x₀ u₀))
    (hgradφ_eq :
      gradientWithin φ Q₂ u₀ =
        (InnerProductSpace.toDual ℝ E₂).symm (A (x₀ u₀)) - gradientWithin hatφ Q₂ u₀)
    (hhatφ_model :
      ∀ ⦃u : E₂⦄, u ∈ Q₂ →
        -hatφ u ≤
          -hatφ u₀ - inner ℝ (gradientWithin hatφ Q₂ u₀) (u - u₀) +
            (L₂φ : ℝ) * d₂ u -
            ((L₂φ : ℝ) / 2) * ‖u - u₀‖ ^ (2 : ℕ)) :
    smoothedPrimalObjective A Q₂ hatf hatφ d₂ (L₂φ : ℝ) (x₀ u₀) ≤
      φ u₀ +
        inner ℝ (gradientWithin φ Q₂ u₀) (V u₀ - u₀) -
        ((L₂φ : ℝ) / 2) * ‖V u₀ - u₀‖ ^ (2 : ℕ) := by
  let model : E₂ → ℝ := fun u ↦
    φ u₀ +
      inner ℝ (gradientWithin φ Q₂ u₀) (u - u₀) -
      ((L₂φ : ℝ) / 2) * ‖u - u₀‖ ^ (2 : ℕ)
  have hsSup_le :
      sSup (smoothedPrimalObjectiveMaximand A hatφ d₂ (L₂φ : ℝ) (x₀ u₀) '' Q₂) ≤
        model (V u₀) - hatf (x₀ u₀) := by
    refine csSup_le ?_ ?_
    · exact ⟨_, Set.mem_image_of_mem _ hu₀⟩
    · intro y hy
      rcases hy with ⟨u, hu, rfl⟩
      have hmaximand :=
        smoothed_primal_maximand_le_base_quadratic_model
          A hφ_eq hgradφ_eq hhatφ_model hu
      have hmodel_le : model u ≤ model (V u₀) := (isMaxOn_iff.mp hV_max) u hu
      exact hmaximand.trans (sub_le_sub_right hmodel_le (hatf (x₀ u₀)))
  -- Pass the pointwise image bound through the owner supremum formula.
  rw [smoothedPrimalObjective_apply]
  dsimp [model] at hsSup_le ⊢
  linarith

/-- For a valid Lipschitz within-gradient on a convex feasible set, the lower
quadratic model at `u₀`, evaluated at the feasible point `V u₀`, is at most
the dual value `φ (V u₀)`. -/
private lemma quadratic_model_at_V_le_dual_value
    {Q₂ : Set E₂} {φ : E₂ → ℝ} {V : E₂ → E₂} {u₀ : E₂} {L₂φ : NNReal}
    (hQ₂_convex : Convex ℝ Q₂)
    (hu₀ : u₀ ∈ Q₂)
    (hφ_hasGradientWithinAt :
      ∀ ⦃u : E₂⦄, u ∈ Q₂ →
        HasGradientWithinAt φ (gradientWithin φ Q₂ u) Q₂ u)
    (hφ_gradient_lipschitz :
      LipschitzOnWith L₂φ (fun u ↦ gradientWithin φ Q₂ u) Q₂)
    (hVu₀ : V u₀ ∈ Q₂) :
    φ u₀ +
        inner ℝ (gradientWithin φ Q₂ u₀) (V u₀ - u₀) -
        ((L₂φ : ℝ) / 2) * ‖V u₀ - u₀‖ ^ (2 : ℕ) ≤
      φ (V u₀) := by
  simpa using
    ReasLib.Analysis.Calculus.gradientWithin_lower_quadratic_model hQ₂_convex hφ_hasGradientWithinAt
      hφ_gradient_lipschitz hu₀ hVu₀

/-- Suppose the within-gradient of `φ` is valid and `L₂φ`-Lipschitz on the convex
set `Q₂`, and `V u₀` is a feasible maximizer of the lower quadratic model at the
feasible point `u₀`. Under the base value and gradient identities and the
penalty-corrected upper model for `-hatφ`, the excessive-gap inequality
holds at `x₀ u₀` and `V u₀` with smoothing parameter `L₂φ`. -/
theorem smoothedPrimalObjective_le_dualValue_of_isMaxOn
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) {Q₂ : Set E₂}
    {φ hatφ : E₂ → ℝ} {hatf : E₁ → ℝ} {d₂ : E₂ → ℝ}
    {x₀ : E₂ → E₁} {V : E₂ → E₂} {u₀ : E₂} {L₂φ : NNReal}
    (hQ₂_convex : Convex ℝ Q₂)
    (hu₀ : u₀ ∈ Q₂)
    (hφ_hasGradientWithinAt :
      ∀ ⦃u : E₂⦄, u ∈ Q₂ →
        HasGradientWithinAt φ (gradientWithin φ Q₂ u) Q₂ u)
    (hφ_gradient_lipschitz :
      LipschitzOnWith L₂φ (fun u ↦ gradientWithin φ Q₂ u) Q₂)
    (hV_max :
      IsMaxOn
        (fun u ↦
          φ u₀ +
            inner ℝ (gradientWithin φ Q₂ u₀) (u - u₀) -
              ((L₂φ : ℝ) / 2) * ‖u - u₀‖ ^ (2 : ℕ))
        Q₂
        (V u₀))
    (hVu₀ : V u₀ ∈ Q₂)
    (hφ_eq :
      φ u₀ = -hatφ u₀ + A (x₀ u₀) u₀ + hatf (x₀ u₀))
    (hgradφ_eq :
      gradientWithin φ Q₂ u₀ =
        (InnerProductSpace.toDual ℝ E₂).symm (A (x₀ u₀)) - gradientWithin hatφ Q₂ u₀)
    (hhatφ_model :
      ∀ ⦃u : E₂⦄, u ∈ Q₂ →
        -hatφ u ≤
          -hatφ u₀ - inner ℝ (gradientWithin hatφ Q₂ u₀) (u - u₀) +
            (L₂φ : ℝ) * d₂ u -
            ((L₂φ : ℝ) / 2) * ‖u - u₀‖ ^ (2 : ℕ)) :
    smoothedPrimalObjective A Q₂ hatf hatφ d₂ (L₂φ : ℝ) (x₀ u₀) ≤
      φ (V u₀) := by
  have hobjective_le_model :
      smoothedPrimalObjective A Q₂ hatf hatφ d₂ (L₂φ : ℝ) (x₀ u₀) ≤
        φ u₀ +
          inner ℝ (gradientWithin φ Q₂ u₀) (V u₀ - u₀) -
          ((L₂φ : ℝ) / 2) * ‖V u₀ - u₀‖ ^ (2 : ℕ) :=
    smoothed_primal_objective_le_quadratic_model_at_V
      A hu₀ hV_max hφ_eq hgradφ_eq hhatφ_model
  have hmodel_le_dual :
      φ u₀ +
          inner ℝ (gradientWithin φ Q₂ u₀) (V u₀ - u₀) -
          ((L₂φ : ℝ) / 2) * ‖V u₀ - u₀‖ ^ (2 : ℕ) ≤
        φ (V u₀) :=
    quadratic_model_at_V_le_dual_value hQ₂_convex hu₀
      hφ_hasGradientWithinAt hφ_gradient_lipschitz hVu₀
  -- Chain the owner-level supremum estimate with the smooth lower-model inequality at `V u₀`.
  exact hobjective_le_model.trans hmodel_le_dual

end

end ReasLib.Optimization.Duality
