/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.IndexedConstraintProblem.EuclideanKKT
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import ReasLib.Analysis.Convex.Optimality

/-!
# KKT sufficiency for convex minimization

A Euclidean KKT point is a global minimizer if the objective is convex on the
feasible set and the objective and constraints are differentiable at the point.
Along each feasible segment, equality constraints have zero directional
pairings and active inequalities have nonnegative pairings. Stationarity and
complementary slackness then give a nonnegative objective derivative along the
segment, so convexity yields the objective comparison.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 8.
-/

public section

open scoped BigOperators

namespace ReasLib.IndexedConstraintProblem

variable {ι : Type*} [Fintype ι] {n : ℕ} {E I : Set ι}
variable {problem : IndexedConstraintProblem ι (Fin n → ℝ) E I}
variable {xStar x : Fin n → ℝ} {lam : ι → ℝ}

/-- Along a feasible displacement from a Euclidean KKT point, equality pairings vanish,
active inequality pairings have nonnegative weights and values, and inactive inequality
multipliers vanish. Consequently the weighted sum is nonnegative. -/
private theorem weighted_constraint_pairing_nonneg_of_feasible
    (h_kkt : problem.IsEuclideanKKTPoint (WithLp.toLp 2 xStar) lam)
    (h_constraints : problem.HasDifferentiableConstraintsAt xStar)
    (h_convex : ConvexOn ℝ problem.toMinimizationProblem.feasibleSet problem.objective)
    (hx : x ∈ problem.toMinimizationProblem.feasibleSet) :
    0 ≤ ∑ i : ι, lam i * problem.linearizedConstraintPairing xStar (x - xStar) i := by
  obtain ⟨hxStar, hdual, _, hslack⟩ :=
    (problem.isEuclideanKKTPoint_iff (WithLp.toLp 2 xStar) lam).1 h_kkt
  have htangent :=
    sub_mem_posTangentConeAt_of_segment_subset (h_convex.1.segment_subset hxStar hx)
  have hlinearized := (problem.mem_linearizedFeasibleDirectionSet_iff xStar (x - xStar)).1
    (problem.posTangentConeAt_subset_linearized_of_differentiable xStar hxStar
      h_constraints htangent)
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hi : i ∈ E ∪ I := problem.cover ▸ Set.mem_univ i
  rcases hi with heq | hineq
  · rw [hlinearized.eq_pairing_eq_zero i heq, mul_zero]
  · by_cases hactive : problem.constraint i xStar = 0
    · exact mul_nonneg (hdual i hineq) (hlinearized.activeIneq_pairing_nonneg i
        ((problem.mem_activeInequalityIndices_iff xStar i).2 ⟨hineq, hactive⟩))
    · have hlam : lam i = 0 := (mul_eq_zero.mp (hslack i hineq)).resolve_right hactive
      rw [hlam, zero_mul]

/-- A Euclidean KKT point minimizes the objective on the feasible set when the objective
and every constraint are differentiable at that point and the objective is convex on
the feasible set. Stationarity and the constraint signs give a nonnegative objective
derivative along each feasible displacement. -/
theorem IsEuclideanKKTPoint.isMinOn_of_convexOn
    (h_kkt : problem.IsEuclideanKKTPoint (WithLp.toLp 2 xStar) lam)
    (h_objective : DifferentiableAt ℝ problem.objective xStar)
    (h_constraints : problem.HasDifferentiableConstraintsAt xStar)
    (h_convex : ConvexOn ℝ problem.toMinimizationProblem.feasibleSet problem.objective) :
    IsMinOn problem.objective problem.toMinimizationProblem.feasibleSet xStar := by
  have hxStar := ((problem.isEuclideanKKTPoint_iff (WithLp.toLp 2 xStar) lam).1 h_kkt).1
  apply (h_convex.isMinOn_iff_forall_hasFDerivWithinAt_nonneg hxStar
    h_objective.hasFDerivAt.hasFDerivWithinAt).2
  intro x hx
  rw [h_kkt.objective_fderiv_eq_sum h_objective h_constraints]
  exact weighted_constraint_pairing_nonneg_of_feasible h_kkt h_constraints h_convex hx

/-- The objective at a Euclidean KKT point is bounded above by its value at every feasible
point when the objective and all constraints are differentiable at the KKT point and
the objective is convex on the feasible set. -/
theorem IsEuclideanKKTPoint.objective_le_of_convexOn
    (h_kkt : problem.IsEuclideanKKTPoint (WithLp.toLp 2 xStar) lam)
    (h_objective : DifferentiableAt ℝ problem.objective xStar)
    (h_constraints : problem.HasDifferentiableConstraintsAt xStar)
    (h_convex : ConvexOn ℝ problem.toMinimizationProblem.feasibleSet problem.objective)
    (hx : x ∈ problem.toMinimizationProblem.feasibleSet) :
    problem.objective xStar ≤ problem.objective x :=
  (isMinOn_iff.mp (h_kkt.isMinOn_of_convexOn h_objective h_constraints h_convex)) x hx

end ReasLib.IndexedConstraintProblem
