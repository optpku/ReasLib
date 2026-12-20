/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LineSearch.Wolfe
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# A differentiable profile with no weak Wolfe step

The decreasing affine profile `t ↦ -t` has constant slope `-1`. The weak
Wolfe–Powell curvature inequality for this profile would require the curvature
parameter to be at least one. Thus every real trial step fails the rule for
admissible parameters.
-/

public section

namespace LineSearch.Wolfe

/-- Any weak Wolfe–Powell step for the profile `t ↦ -t` forces the curvature
parameter `σ` to satisfy `1 ≤ σ`. -/
private lemma one_le_sigma_of_neg_id_step
    {ρ σ α : ℝ}
    (h_wolfe_step : WolfePowellCondition (fun t : ℝ ↦ -t) (deriv (fun t : ℝ ↦ -t)) ρ σ α) :
    1 ≤ σ := by
  -- Only the curvature clause matters for this constant-slope profile.
  have h_curvature : σ * (-1 : ℝ) ≤ (-1 : ℝ) := by
    simpa only [deriv_neg''] using h_wolfe_step.curvature
  have h_neg : -σ ≤ (-1 : ℝ) := by
    simpa only [mul_neg, mul_one] using h_curvature
  exact neg_le_neg_iff.mp h_neg

/-- If `σ < 1`, the profile `t ↦ -t` admits no weak Wolfe–Powell step. -/
private lemma neg_id_no_step
    {ρ σ : ℝ}
    (h_sigma_lt_one : σ < 1) :
    ∀ α : ℝ, ¬ WolfePowellCondition (fun t : ℝ ↦ -t) (deriv (fun t : ℝ ↦ -t)) ρ σ α := by
  intro α h_wolfe_step
  -- The curvature bound forces `σ ≥ 1`, contradicting the parameter range.
  have h_sigma_ge_one : 1 ≤ σ := one_le_sigma_of_neg_id_step h_wolfe_step
  exact (not_lt_of_ge h_sigma_ge_one) h_sigma_lt_one

/-- For admissible coefficients `0 < ρ < σ < 1`, there is a globally differentiable
real line-search profile `φ` for which every real steplength fails the weak Wolfe–Powell
rule with slope function `deriv φ`. -/
theorem exists_profile_without_step
    (ρ σ : ℝ)
    (h_wolfe : WolfePowellParameters ρ σ) :
    ∃ φ : ℝ → ℝ, Differentiable ℝ φ ∧
      ∀ α : ℝ, ¬ WolfePowellCondition φ (deriv φ) ρ σ α := by
  refine ⟨fun α ↦ -α, ?_, ?_⟩
  · exact (differentiable_neg : Differentiable ℝ (Neg.neg : ℝ → ℝ))
  · exact neg_id_no_step h_wolfe.sigma_lt_one

end LineSearch.Wolfe
