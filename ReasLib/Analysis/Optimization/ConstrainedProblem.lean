module

public import ReasLib.Analysis.Convex.Function
public import ReasLib.Topology.Instances.EReal.Function

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A constrained convex Lipschitz minimization problem has a nonempty closed convex
feasible set and a globally convex real-valued objective with the specified Lipschitz bound. -/
class IsConvexLipschitzConstrainedMinimizationProblem
    (h : E → ℝ) (C : Set E) (ℓh : NNReal) : Prop where
  constraint_nonempty : C.Nonempty
  constraint_closed : IsClosed C
  constraint_convex : Convex ℝ C
  objective_convex : ConvexOn ℝ Set.univ h
  objective_lipschitz : LipschitzWith ℓh h

/-- Nonemptiness, closedness and convexity of the feasible set, together with global
convexity and the specified Lipschitz bound for the objective, form a constrained convex
Lipschitz minimization problem. -/
instance IsConvexLipschitzConstrainedMinimizationProblem.of_facts
    (h : E → ℝ) (C : Set E) (ℓh : NNReal)
    [facts : Fact (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      ConvexOn ℝ Set.univ h ∧ LipschitzWith ℓh h)] :
    IsConvexLipschitzConstrainedMinimizationProblem h C ℓh where
  constraint_nonempty := facts.out.1
  constraint_closed := facts.out.2.1
  constraint_convex := facts.out.2.2.1
  objective_convex := facts.out.2.2.2.1
  objective_lipschitz := facts.out.2.2.2.2

/-- A constrained convex Lipschitz minimization problem canonically makes the real-valued
objective proper after coercion to `EReal`. -/
theorem IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_proper
    {h : E → ℝ} {C : Set E} {ℓh : NNReal}
    (hproblem : IsConvexLipschitzConstrainedMinimizationProblem h C ℓh) :
    IsProperExtendedRealFunction h.toEReal :=
  Function.toEReal_isProper h

/-- A constrained convex Lipschitz minimization problem makes the real-valued objective
lower semicontinuous after coercion to `EReal`. -/
theorem IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_lowerSemicontinuous
    {h : E → ℝ} {C : Set E} {ℓh : NNReal}
    (hproblem : IsConvexLipschitzConstrainedMinimizationProblem h C ℓh) :
    LowerSemicontinuous h.toEReal :=
  Function.toEReal_lowerSemicontinuous_of_lipschitz hproblem.objective_lipschitz

/-- A constrained convex Lipschitz minimization problem makes the real-valued objective convex
after coercion to `EReal`. -/
theorem IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_convex
    {h : E → ℝ} {C : Set E} {ℓh : NNReal}
    (hproblem : IsConvexLipschitzConstrainedMinimizationProblem h C ℓh) :
    is_convex_function h.toEReal :=
  Function.toEReal_isConvexFunction hproblem.objective_convex

end
