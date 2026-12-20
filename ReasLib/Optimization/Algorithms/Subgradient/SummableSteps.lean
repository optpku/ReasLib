/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.Subgradient.Iteration
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Convergence of iterates with summable stepsizes

In a complete real normed space, a recurrence that subtracts a summable
stepsize sequence times uniformly bounded directions has summable
successive distances. The iterates are therefore Cauchy and converge.

The result specializes to coordinatewise subgradient steps and to
trajectories satisfying `IsMethodSequence`.
-/

public section

namespace ReasLib.Optimization.Subgradient

/-- In a complete real normed space, iterates obtained by subtracting a summable real stepsize
sequence times uniformly norm-bounded directions converge. -/
theorem tendsto_of_summable_smul_steps
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (α : ℕ → ℝ)
    (x g : ℕ → E)
    (S : NNReal)
    (hα_summable : Summable α)
    (hstep : ∀ t : ℕ, x (t + 1) = x t - α t • g t)
    (hbounded : ∀ t : ℕ, ‖g t‖ ≤ (S : ℝ)) :
    ∃ x_limit : E, Filter.Tendsto x Filter.atTop (nhds x_limit) := by
  have hdist : ∀ t : ℕ, dist (x t) (x t.succ) ≤ ‖α t‖ * (S : ℝ) := by
    intro t
    rw [dist_eq_norm, hstep t, sub_sub_cancel, norm_smul]
    exact mul_le_mul_of_nonneg_left (hbounded t) (norm_nonneg _)
  have hmajorant : Summable (fun t : ℕ ↦ ‖α t‖ * (S : ℝ)) := by
    simpa only [Real.norm_eq_abs] using hα_summable.abs.mul_right (S : ℝ)
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ hdist hmajorant)

variable {n : ℕ}

/-- A coordinatewise subgradient-style recurrence with summable real stepsizes and uniformly
norm-bounded directions converges to a point in the coordinate space. -/
theorem tendsto_of_summable_steps
    (α : ℕ → ℝ)
    (x g : ℕ → Fin n → ℝ)
    (S : NNReal)
    (hα_summable : Summable α)
    (hstep : ∀ t : ℕ, x (t + 1) = _root_.subgradient_step (x t) (g t) (α t))
    (hbounded : ∀ t : ℕ, norm (g t) ≤ (S : ℝ)) :
    ∃ x_limit : Fin n → ℝ, Filter.Tendsto x Filter.atTop (nhds x_limit) := by
  refine tendsto_of_summable_smul_steps α x g S hα_summable (fun t ↦ ?_) hbounded
  simpa only [step_eq_add_neg_smul, neg_smul, sub_eq_add_neg] using hstep t

/-- A subgradient method sequence with summable real stepsizes and uniformly norm-bounded
subgradients converges to a point in the coordinate space. -/
theorem IsMethodSequence.tendsto_of_summable_steps
    {f : (Fin n → ℝ) → ℝ}
    {α : ℕ → ℝ}
    {x g : ℕ → Fin n → ℝ}
    {S : NNReal}
    (hα_summable : Summable α)
    (hmethod : IsMethodSequence f α x g)
    (hbounded : ∀ t : ℕ, norm (g t) ≤ (S : ℝ)) :
    ∃ x_limit : Fin n → ℝ, Filter.Tendsto x Filter.atTop (nhds x_limit) :=
  ReasLib.Optimization.Subgradient.tendsto_of_summable_steps
    α x g S hα_summable hmethod.step_eq hbounded

end ReasLib.Optimization.Subgradient
