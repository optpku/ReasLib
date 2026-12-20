/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import ReasLib.Order.Minimizer
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import ReasLib.Analysis.Convex.Subdifferential.Optimality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Objective gap bounds from subgradients

When a real-valued function has a global minimizer, the difference between its value at
a point and the minimum is bounded by the operator norm of any continuous subgradient
at that point times the distance to a minimizer. Taking the infimum over all minimizers
gives the corresponding bound with the distance to the solution set.
-/

public section

open Metric

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The objective gap at `z` is bounded by the norm of any subgradient at `z`
times the distance to any global minimizer `y`. -/
lemma objectiveGap_le_subgradientNorm_mul_dist
    (f : E → ℝ)
    (h_solution : (unconstrained_problem_solutions f).Nonempty)
    {z y : E} (hy : y ∈ unconstrained_problem_solutions f) {ξ : StrongDual ℝ E} (hξ : ξ ∈ subdifferentialAt f z) :
    f z - iInf f ≤ ‖ξ‖ * ‖z - y‖ := by
  have hy_eq : f y = iInf f :=
    (mem_unconstrained_problem_solutions_iff_eq_iInf f h_solution y).1 hy
  have h_subgrad :
      f y ≥ f z + ξ (y - z) :=
    (mem_subdifferentialAt_iff f z ξ).1 hξ y
  have h_eval :
      ξ (y - z) = -ξ (z - y) := by
    simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
  have h_opnorm :
      ξ (z - y) ≤ ‖ξ‖ * ‖z - y‖ := by
    exact le_trans (le_abs_self _) (by
      simpa [Real.norm_eq_abs] using ξ.le_opNorm (z - y))
  rw [h_eval] at h_subgrad
  -- Insert the minimizer identity and then bound the resulting dual evaluation by the operator
  -- norm estimate.
  calc
    f z - iInf f ≤ ξ (z - y) := by
      rw [← hy_eq]
      linarith
    _ ≤ ‖ξ‖ * ‖z - y‖ := h_opnorm

/-- For an objective attaining its minimum, the objective gap at `z` is bounded by the
norm of any subgradient at `z` times the distance to the set of global minimizers. -/
lemma objectiveGap_le_subgradientNorm_mul_infDist
    (f : E → ℝ)
    (h_solution : (unconstrained_problem_solutions f).Nonempty)
    {z : E} {ξ : StrongDual ℝ E} (hξ : ξ ∈ subdifferentialAt f z) :
    f z - iInf f ≤ ‖ξ‖ * infDist z (unconstrained_problem_solutions f) := by
  by_cases hnorm : ‖ξ‖ = 0
  · -- A zero-norm subgradient is the zero functional, so the point is already optimal.
    have hξ_zero : ξ = 0 := norm_eq_zero.mp hnorm
    have hz_mem : z ∈ unconstrained_problem_solutions f := by
      apply mem_unconstrained_problem_solutions_iff.mpr
      apply isMinOn_univ_iff_zero_mem_subdifferentialAt.mpr
      simpa [hξ_zero] using hξ
    have hz_eq : f z = iInf f :=
      (mem_unconstrained_problem_solutions_iff_eq_iInf f h_solution z).1 hz_mem
    rw [hz_eq, sub_self, hnorm, zero_mul]
  · have hnorm_ne : 0 ≠ ‖ξ‖ := by
      simpa [eq_comm] using hnorm
    have hnorm_pos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg _) hnorm_ne
    have h_div_le :
        (f z - iInf f) / ‖ξ‖ ≤ infDist z (unconstrained_problem_solutions f) := by
      -- Divide the pointwise distance bound by the positive norm, then pass to the infimum.
      refine (Metric.le_infDist h_solution).2 ?_
      intro y hy
      exact (div_le_iff₀ hnorm_pos).2 <| by
        simpa [dist_eq_norm, mul_comm, mul_left_comm, mul_assoc] using
          objectiveGap_le_subgradientNorm_mul_dist f h_solution hy hξ
    -- Multiply the infimum bound back by `‖ξ‖` to recover the original gap.
    calc
      f z - iInf f = ‖ξ‖ * ((f z - iInf f) / ‖ξ‖) := by
        field_simp [hnorm]
      _ ≤ ‖ξ‖ * infDist z (unconstrained_problem_solutions f) :=
        mul_le_mul_of_nonneg_left h_div_le (norm_nonneg _)
