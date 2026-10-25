module

public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_2
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_2
public import ReasLib.Analysis.Convex.ConstrainedFunction

@[expose] public section

open Set

universe u

variable {E : Type u}

#check (_root_.constrained_problem_objective : (E → EReal) → Set E → E → EReal)

/- Definition 3.15: if `f` never takes the value `⊥` outside `C`, then the constrained
objective is `f + δ_C`. -/
#check (_root_.constrained_problem_objective_eq_add_extendedIndicator :
  ∀ (f : E → EReal) (C : Set E), (∀ x ∉ C, f x ≠ ⊥) →
    constrained_problem_objective f C = f + extendedIndicator C)

#check (_root_.constrained_problem_objective_of_mem :
  ∀ (f : E → EReal) {C : Set E} {x : E}, x ∈ C →
    constrained_problem_objective f C x = f x)

#check (_root_.constrained_problem_objective_of_not_mem :
  ∀ (f : E → EReal) {C : Set E} {x : E}, x ∉ C →
    constrained_problem_objective f C x = ⊤)

#check (_root_.mem_effective_domain_constrained_problem_objective :
  ∀ (f : E → EReal) (C : Set E) (x : E),
    x ∈ effective_domain (constrained_problem_objective f C) ↔
      x ∈ C ∧ x ∈ effective_domain f)

#check (_root_.effective_domain_constrained_problem_objective :
  ∀ (f : E → EReal) (C : Set E),
    effective_domain (constrained_problem_objective f C) = C ∩ effective_domain f)

#check (_root_.realEpigraph_constrained_problem_objective :
  ∀ (f : E → EReal) (C : Set E),
    realEpigraph (constrained_problem_objective f C) =
      (C ×ˢ (Set.univ : Set ℝ)) ∩ realEpigraph f)

section

variable [AddCommMonoid E] [Module ℝ E]

#check (_root_.is_convex_function_constrained_problem_objective :
  ∀ {f : E → EReal} {C : Set E}, is_convex_function f → Convex ℝ C →
    is_convex_function (constrained_problem_objective f C))

end
