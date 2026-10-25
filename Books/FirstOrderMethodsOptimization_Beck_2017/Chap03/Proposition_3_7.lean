module

public import ReasLib.Analysis.Convex.Subdifferential.Existence

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Proposition 3.7: for a convex extended-real-valued function, the relative interior of `dom(f)`
is contained in the domain of the subdifferential. -/
#check (_root_.mem_subdifferential_domain_of_mem_intrinsicInterior_effective_domain :
  ∀ (f : E → EReal) (x : E), is_convex_function f →
    x ∈ intrinsicInterior ℝ (effective_domain f) → x ∈ subdifferential_domain f)

end
