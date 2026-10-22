import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_4_2
import ReasLib.Analysis.Convex.ConstrainedFunction

universe u

section

variable {E : Type u}

/- Definition 13.9: global minimizers of the constrained objective are exactly feasible
minimizers when the feasible set meets the effective domain. -/
#check (_root_.isMinOn_constrained_problem_objective_iff :
  ∀ {f : E → EReal} {C : Set E} {x : E},
    (C ∩ effective_domain f).Nonempty →
      (IsMinOn (constrained_problem_objective f C) Set.univ x ↔ x ∈ C ∧ IsMinOn f C x))

/- Definition 13.9: the composite objective with the extended indicator has exactly the feasible
minimizers when the feasible set meets the effective domain and `f` avoids `⊥` outside it. -/
#check (_root_.isMinOn_add_extendedIndicator_iff :
  ∀ {f : E → EReal} {C : Set E} {x : E},
    (C ∩ effective_domain f).Nonempty → (∀ y ∉ C, f y ≠ ⊥) →
      (IsMinOn (composite_model_objective f (extendedIndicator C)) Set.univ x ↔
        x ∈ C ∧ IsMinOn f C x))

end
