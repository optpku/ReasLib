/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Closed dual balls of seminorms

For a real seminorm `p` and radius `γ`, the closed dual ball consists
of continuous linear functionals `g` satisfying `|g x| ≤ γ * p x`
for every vector `x`. For the ambient norm seminorm and a nonnegative
radius, this is the ordinary operator-norm closed ball centered at zero.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 7.
-/

@[expose] public section

open Metric

universe u

variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed dual ball of radius `γ` for the seminorm `p` consists of the continuous
linear functionals satisfying the pointwise estimate `|g x| ≤ γ * p x`. -/
def dualClosedBall (p : Seminorm ℝ E) (γ : ℝ) : Set (StrongDual ℝ E) :=
  {g | ∀ x : E, |g x| ≤ γ * p x}

/-- Membership in `dualClosedBall p γ` is exactly the defining dual support estimate. -/
@[simp] theorem mem_dualClosedBall_iff
    (p : Seminorm ℝ E) (γ : ℝ) (g : StrongDual ℝ E) :
    g ∈ dualClosedBall p γ ↔ ∀ x : E, |g x| ≤ γ * p x :=
  Iff.rfl

/-- For the ambient norm seminorm and a nonnegative radius, `dualClosedBall` is the
operator-norm closed ball centered at zero in the continuous dual. -/
theorem dualClosedBall_normSeminorm_eq_closedBall
    (γ : ℝ) (hγ : 0 ≤ γ) :
    dualClosedBall (normSeminorm ℝ E) γ = closedBall (0 : StrongDual ℝ E) γ := by
  ext g
  rw [mem_dualClosedBall_iff, Metric.mem_closedBall, dist_zero_right]
  simpa only [coe_normSeminorm, Real.norm_eq_abs] using
    (ContinuousLinearMap.opNorm_le_iff (f := g) hγ).symm
