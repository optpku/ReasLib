module

public import ReasLib.Optimization.Optimality.BoundarySolution

universe u v

/- Assumption 13.17: the feasible set has nonempty interior, and the chosen optimal solution
lies on its boundary but is not an extreme point. -/
#check (IsBoundaryNonExtremeOptimalSolution.{u, v} :
  ∀ {E : Type u} {α : Type v} [Preorder α] [TopologicalSpace E]
    [AddCommMonoid E] [SMul ℝ E], (E → α) → Set E → E → Prop)

#check (IsBoundaryNonExtremeOptimalSolution.iff.{u, v} :
  ∀ {E : Type u} {α : Type v} [Preorder α] [TopologicalSpace E]
    [AddCommMonoid E] [SMul ℝ E] {F : E → α} {Ω : Set E} {xStar : E},
    IsBoundaryNonExtremeOptimalSolution F Ω xStar ↔
      (interior Ω).Nonempty ∧ xStar ∈ constrained_problem_solutions F Ω ∧
        xStar ∈ frontier Ω ∧ xStar ∉ Ω.extremePoints ℝ)

#check (IsBoundaryNonExtremeOptimalSolution.instFactMemConstrainedProblemSolutions.{u, v} :
  ∀ {E : Type u} {α : Type v} [Preorder α] [TopologicalSpace E]
    [AddCommMonoid E] [SMul ℝ E] {F : E → α} {Ω : Set E} {xStar : E}
    [IsBoundaryNonExtremeOptimalSolution F Ω xStar],
    Fact (xStar ∈ constrained_problem_solutions F Ω))
