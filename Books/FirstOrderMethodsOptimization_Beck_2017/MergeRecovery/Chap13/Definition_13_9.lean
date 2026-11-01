import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_4_2
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_9
import ReasLib.Analysis.Convex.ConstrainedFunction
import ReasLib.MergeRecovery.PrivateAccess

universe u

section

variable {E : Type u}

/- Definition 13.9 is a `bridge/view` specialization of the Chapter 10 constrained/composite
owner API.

Domain sampling in the relevant optimization owner layer:
- `constrained_problem_objective` from Chapter 3 for `min {f x : x ∈ C}`;
- `constrained_problem_solutions` and `unconstrained_problem_solutions` from Chapter 8 for the
  solution-set owners;
- `composite_model_objective` from Chapter 10 for the composite objective `f + g`;
- the Chapter 10 bridge theorems
  `unconstrained_problem_solutions_constrained_problem_objective_eq` and
  `unconstrained_problem_solutions_composite_indicator_eq`.

Primitive data are only `f`, `C`, and the indicator specialization `g = extendedIndicator C`.
The Chapter 10 solution-set equalities are the owner-level statements; the `IsMinOn` lemmas below
are thin companions obtained by rewriting membership in those owner sets. This keeps feasibility
explicit on the constrained side, which is mathematically necessary. -/

/- Definition 13.9: the constrained objective already has the canonical owner-level solution-set
bridge in Chapter 10. -/
theorem isMinOn_composite_model_objective_extendedIndicator_iff
    {f : E → EReal} {C : Set E} {x : E} (hC_dom : (C ∩ effective_domain f).Nonempty)
    (h_ne_bot : ∀ y ∉ C, f y ≠ ⊥) :
    IsMinOn (composite_model_objective f (extendedIndicator C)) Set.univ x ↔
      x ∈ C ∧ IsMinOn f C x := by
  rw [← mem_unconstrained_problem_solutions_iff,
    unconstrained_problem_solutions_composite_indicator_eq
      f C hC_dom h_ne_bot,
    mem_constrained_problem_solutions_iff]

end
