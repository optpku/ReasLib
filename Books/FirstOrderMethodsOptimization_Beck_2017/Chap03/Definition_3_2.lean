module

public import Mathlib.Analysis.Convex.Basic
public import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_1
public import ReasLib.Analysis.Convex.Subdifferential

@[expose] public section

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

#check (_root_.subdifferential : (E → EReal) → E → Set (Module.Dual ℝ E))

/- Definition 3.2: membership in the subdifferential means being a subgradient at the given
point. -/
#check (_root_.mem_subdifferential :
  ∀ {f : E → EReal} {x : E} {g : Module.Dual ℝ E},
    g ∈ ∂ f(x) ↔ is_subgradient_at f x g)

#check (_root_.subdifferential_eq_empty_of_not_mem_effective_domain :
  ∀ {f : E → EReal} {x : E}, x ∉ effective_domain f → ∂ f(x) = ∅)


#check (_root_.convex_subdifferential :
  ∀ (f : E → EReal) (x : E), Convex ℝ (∂ f(x)))

end
