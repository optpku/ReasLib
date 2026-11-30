module

public import ReasLib.Order.Minimizer
public import Mathlib.Topology.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Extreme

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
