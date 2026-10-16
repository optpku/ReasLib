import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Assumption_13_17
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_79d6482732430e52a166e44e




-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} {α : Type*} [Preorder α]
variable [TopologicalSpace E] [AddCommMonoid E] [SMul ℝ E]

/- Assumption 13.17 is `source-facing`: it adds geometric hypotheses to a constrained problem with
feasible set `Ω` and chosen optimizer `xStar`.

Domain sampling against mathlib identifies the owner abstractions already present for each clause:
- `constrained_problem_solutions` from Chapter 8 for the constrained optimal-solution condition,
  with `mem_constrained_problem_solutions_iff` supplying the derived feasibility/minimizer view;
- `interior` and `frontier` for the topological position of `Ω` and `xStar`;
- `Ω.extremePoints ℝ` for the non-extremality clause.

The clean statement surface is therefore a small `Prop`-valued class on `(F, Ω, xStar)`, with the
solution-set membership kept as primitive data and its consequences recovered through the Chapter 8
owner theorem rather than through parallel local projections. -/

/-  Assumption 13.17: for the constrained problem from Definition 13.10, the feasible set `Ω` has
nonempty interior, and the chosen optimal solution `xStar = x*` lies on the boundary of `Ω` but is
not an extreme point of `Ω`. -/


instance recovered_1
    {F : E → α} {Ω : Set E} {xStar : E}
    [h : IsBoundaryNonExtremeOptimalSolution F Ω xStar] :
    Fact (xStar ∈ constrained_problem_solutions F Ω) where
  out := h.mem_constrained_problem_solutions


example : @recovered_1 = @_root_.IsBoundaryNonExtremeOptimalSolution.instFactMemConstrainedProblemSolutions := rfl
#print axioms recovered_1
end



end Recovery_F_79d6482732430e52a166e44e
