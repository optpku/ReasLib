module

public import ReasLib.Analysis.Convex.Subdifferential.Basic

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Proposition 3.6: if an extended-real-valued function is subdifferentiable at every point of
its convex effective domain, then the function is convex. -/
#check (_root_.is_convex_function_of_subdifferentiable_on_convex_effective_domain :
  ∀ {f : E → EReal}, Convex ℝ (effective_domain f) →
    effective_domain f ⊆ subdifferential_domain f → is_convex_function f)

end
