/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration

/-!
# Two-sided Armijo rule for gradient descent

The Armijo predicate requires positive step sizes and differentiability at
each iterate. It bounds the actual objective decrease between two fractions
of the decrease predicted by the linear approximation along the step,
with parameters `0 < α < β < 1`. The accompanying lemmas expose these
bounds and the gradient and positivity assumptions for each step.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 1.
-/

universe u

open scoped Gradient

noncomputable section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A step-size schedule `hₖ` satisfies the Armijo rule for the gradient-method
trajectory started at `x₀` when the objective is differentiable at every iterate, so the
displayed `∇ f(xₖ)` is genuine, `0 < α < β < 1`, every step size is positive, and the
consecutive iterates satisfy the two-sided Armijo decrease bounds. -/
@[expose] public def SatisfiesArmijoRule (f : E → ℝ) (stepSize : ℕ → ℝ) (x0 : E) (α β : ℝ) : Prop :=
  let traj := gradient_method f stepSize x0
  (∀ k : ℕ, DifferentiableAt ℝ f (traj k)) ∧
    0 < α ∧
    α < β ∧
    β < 1 ∧
    (∀ k : ℕ, 0 < stepSize k) ∧
    ∀ k : ℕ,
      α * inner ℝ (∇ f (traj k)) (traj k - traj (k + 1)) ≤
          f (traj k) - f (traj (k + 1)) ∧
        f (traj k) - f (traj (k + 1)) ≤
          β * inner ℝ (∇ f (traj k)) (traj k - traj (k + 1))

namespace SatisfiesArmijoRule

variable {f : E → ℝ} {stepSize : ℕ → ℝ} {x0 : E} {α β : ℝ}

/-- Along an Armijo trajectory, the objective is differentiable at every iterate. -/
public theorem differentiableAt
    (hArmijo : SatisfiesArmijoRule f stepSize x0 α β) (k : ℕ) :
    DifferentiableAt ℝ f (gradient_method f stepSize x0 k) := by
  dsimp [SatisfiesArmijoRule] at hArmijo
  simpa using hArmijo.1 k

/-- Along an Armijo trajectory, the displayed gradient is the genuine gradient at every
iterate. -/
public theorem hasGradientAt
    (hArmijo : SatisfiesArmijoRule f stepSize x0 α β) (k : ℕ) :
    HasGradientAt f (∇ f (gradient_method f stepSize x0 k))
      (gradient_method f stepSize x0 k) :=
  (hArmijo.differentiableAt k).hasGradientAt

/-- The Armijo rule forces the lower parameter to be positive. -/
public theorem alpha_pos
    (hArmijo : SatisfiesArmijoRule f stepSize x0 α β) :
    0 < α := by
  dsimp [SatisfiesArmijoRule] at hArmijo
  rcases hArmijo with ⟨_, hα0, _, _, _, _⟩
  exact hα0

/-- The Armijo parameters satisfy `α < β`. -/
public theorem alpha_lt_beta
    (hArmijo : SatisfiesArmijoRule f stepSize x0 α β) :
    α < β := by
  dsimp [SatisfiesArmijoRule] at hArmijo
  rcases hArmijo with ⟨_, _, hαβ, _, _, _⟩
  exact hαβ

/-- The upper Armijo parameter lies below `1`. -/
public theorem beta_lt_one
    (hArmijo : SatisfiesArmijoRule f stepSize x0 α β) :
    β < 1 := by
  dsimp [SatisfiesArmijoRule] at hArmijo
  rcases hArmijo with ⟨_, _, _, hβ1, _, _⟩
  exact hβ1

/-- Every Armijo step size is positive. -/
public theorem stepSize_pos
    (hArmijo : SatisfiesArmijoRule f stepSize x0 α β) (k : ℕ) :
    0 < stepSize k := by
  dsimp [SatisfiesArmijoRule] at hArmijo
  rcases hArmijo with ⟨_, _, _, _, hstep, _⟩
  exact hstep k

/-- The Armijo rule provides both comparison inequalities at each iterate. -/
public theorem bounds
    (hArmijo : SatisfiesArmijoRule f stepSize x0 α β) (k : ℕ) :
    α * inner ℝ (∇ f (gradient_method f stepSize x0 k))
        (gradient_method f stepSize x0 k - gradient_method f stepSize x0 (k + 1)) ≤
        f (gradient_method f stepSize x0 k) - f (gradient_method f stepSize x0 (k + 1)) ∧
      f (gradient_method f stepSize x0 k) - f (gradient_method f stepSize x0 (k + 1)) ≤
        β * inner ℝ (∇ f (gradient_method f stepSize x0 k))
          (gradient_method f stepSize x0 k - gradient_method f stepSize x0 (k + 1)) := by
  dsimp [SatisfiesArmijoRule] at hArmijo
  rcases hArmijo with ⟨_, _, _, _, _, hbounds⟩
  simpa using hbounds k

/-- The lower Armijo comparison inequality. -/
public theorem lowerBound
    (hArmijo : SatisfiesArmijoRule f stepSize x0 α β) (k : ℕ) :
    α * inner ℝ (∇ f (gradient_method f stepSize x0 k))
        (gradient_method f stepSize x0 k - gradient_method f stepSize x0 (k + 1)) ≤
      f (gradient_method f stepSize x0 k) - f (gradient_method f stepSize x0 (k + 1)) := by
  rcases hArmijo.bounds k with ⟨hlow, _⟩
  exact hlow

/-- The upper Armijo comparison inequality. -/
public theorem upperBound
    (hArmijo : SatisfiesArmijoRule f stepSize x0 α β) (k : ℕ) :
    f (gradient_method f stepSize x0 k) - f (gradient_method f stepSize x0 (k + 1)) ≤
      β * inner ℝ (∇ f (gradient_method f stepSize x0 k))
        (gradient_method f stepSize x0 k - gradient_method f stepSize x0 (k + 1)) := by
  rcases hArmijo.bounds k with ⟨_, hupp⟩
  exact hupp

end SatisfiesArmijoRule

end
