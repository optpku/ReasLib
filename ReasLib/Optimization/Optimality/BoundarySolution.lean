/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Order.Minimizer
public import Mathlib.Topology.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Extreme

/-!
# Non-extreme minimizers on the boundary

This module records a feasible minimizer on the frontier of a set with
nonempty interior, together with its exclusion from the real extreme points
of that set. The class exposes membership in the constrained solution set
and is equivalent to the conjunction of these conditions.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 13.
-/

universe u v

section

variable {E : Type u} {α : Type v} [Preorder α]
variable [TopologicalSpace E] [AddCommMonoid E] [SMul ℝ E]

/-- A boundary non-extreme optimal solution is a feasible minimizer of the objective on a set
with nonempty interior, lies on its frontier, and is not a real extreme point of the set. -/
public class IsBoundaryNonExtremeOptimalSolution
    (F : E → α) (Ω : Set E) (xStar : E) : Prop where
  interior_nonempty : (interior Ω).Nonempty
  mem_constrained_problem_solutions : xStar ∈ constrained_problem_solutions F Ω
  mem_frontier : xStar ∈ frontier Ω
  not_mem_extremePoints : xStar ∉ Ω.extremePoints ℝ

namespace IsBoundaryNonExtremeOptimalSolution

/-- A boundary non-extreme optimal solution canonically provides the chosen optimizer as a
solution of the constrained problem. -/
public instance instFactMemConstrainedProblemSolutions
    {F : E → α} {Ω : Set E} {xStar : E}
    [h : IsBoundaryNonExtremeOptimalSolution F Ω xStar] :
    Fact (xStar ∈ constrained_problem_solutions F Ω) where
  out := h.mem_constrained_problem_solutions

/-- A point is a boundary non-extreme optimal solution exactly when the feasible set has
nonempty interior, the point solves the constrained problem, lies on the frontier, and is not
a real extreme point. -/
public theorem iff {F : E → α} {Ω : Set E} {xStar : E} :
    IsBoundaryNonExtremeOptimalSolution F Ω xStar ↔
      (interior Ω).Nonempty ∧ xStar ∈ constrained_problem_solutions F Ω ∧
        xStar ∈ frontier Ω ∧ xStar ∉ Ω.extremePoints ℝ := by
  constructor
  · intro h
    exact ⟨h.interior_nonempty, h.mem_constrained_problem_solutions,
      h.mem_frontier, h.not_mem_extremePoints⟩
  · rintro ⟨hinterior, hsolution, hfrontier, hnonextreme⟩
    exact ⟨hinterior, hsolution, hfrontier, hnonextreme⟩

/-- Nonempty interior, constrained optimality, frontier membership and non-extremality
canonically make the specified point a boundary non-extreme optimal solution. -/
public instance of_facts (F : E → α) (Ω : Set E) (xStar : E)
    [facts : Fact ((interior Ω).Nonempty ∧ xStar ∈ constrained_problem_solutions F Ω ∧
      xStar ∈ frontier Ω ∧ xStar ∉ Ω.extremePoints ℝ)] :
    IsBoundaryNonExtremeOptimalSolution F Ω xStar where
  interior_nonempty := facts.out.1
  mem_constrained_problem_solutions := facts.out.2.1
  mem_frontier := facts.out.2.2.1
  not_mem_extremePoints := facts.out.2.2.2

end IsBoundaryNonExtremeOptimalSolution

end
