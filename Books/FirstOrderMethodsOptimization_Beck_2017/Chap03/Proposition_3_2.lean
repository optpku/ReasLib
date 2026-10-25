module

public import ReasLib.Analysis.Convex.Subdifferential.Basic

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Proposition 3.2: the subdifferential of the indicator function `δ_S` coincides with the normal
cone of `S` at every point. In this bridge formulation, the textbook nonemptiness hypothesis on
`S` is redundant because both sides are empty outside `S`. -/
#check (_root_.subdifferential_extended_indicator_eq_normal_cone :
  ∀ (S : Set E) (x : E), subdifferential (extendedIndicator S) x = normal_cone S x)

end
