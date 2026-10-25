import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import ReasLib.Analysis.Convex.Subdifferential.Existence

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Proposition 3.7.1: a convex function with nonempty effective domain has nonempty
algebraic subdifferential domain. -/
#check (_root_.subdifferential_domain_nonempty_of_convex_of_effective_domain_nonempty :
  ∀ (f : E → EReal), is_convex_function f → (effective_domain f).Nonempty →
    (subdifferential_domain f).Nonempty)

/- Proposition 3.7.1: a proper convex function has nonempty algebraic subdifferential domain. -/
#check (_root_.subdifferential_domain_nonempty_of_proper_convex :
  ∀ (f : E → EReal), IsProperExtendedRealFunction f → is_convex_function f →
    (subdifferential_domain f).Nonempty)

/- Proposition 3.7.1: a convex function with nonempty effective domain has an effective-domain
point with nonempty algebraic subdifferential. -/
#check (_root_.exists_subdifferentiable_point_in_effective_domain_of_convex :
  ∀ (f : E → EReal), is_convex_function f → (effective_domain f).Nonempty →
    ∃ x ∈ effective_domain f, (subdifferential f x).Nonempty)

alias exists_subdifferentiable_point_in_effective_domain_of_convex_of_effective_domain_nonempty := exists_subdifferentiable_point_in_effective_domain_of_convex

/- Proposition 3.7.1: a proper convex function has an effective-domain point with nonempty
algebraic subdifferential. -/
#check (_root_.exists_subdifferentiable_point_in_effective_domain_of_proper_convex :
  ∀ (f : E → EReal), IsProperExtendedRealFunction f → is_convex_function f →
    ∃ x ∈ effective_domain f, (subdifferential f x).Nonempty)

end
