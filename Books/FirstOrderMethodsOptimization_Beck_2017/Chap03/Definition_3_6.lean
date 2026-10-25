import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_5
import ReasLib.Analysis.Convex.Subdifferential.Basic

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- The domain `dom(∂ f)` is defined as `{x | (subdifferential f x).Nonempty}`,
the set of points where the extended-real-valued function is subdifferentiable. -/
#check (_root_.subdifferential_domain : (E → EReal) → Set E)

/- Definition 3.6: membership in the domain of the subdifferential means that the
subdifferential at the point is nonempty. -/
#check (_root_.mem_subdifferential_domain :
  ∀ {f : E → EReal} {x : E},
    x ∈ subdifferential_domain f ↔ (subdifferential f x).Nonempty)

/- Every point in the domain of the subdifferential belongs to the effective domain. -/
#check (@_root_.subdifferential_domain_subset_effective_domain E _ _ :
  ∀ {f : E → EReal}, subdifferential_domain f ⊆ effective_domain f)

end
