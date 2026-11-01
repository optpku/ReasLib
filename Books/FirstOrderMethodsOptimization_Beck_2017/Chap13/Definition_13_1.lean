module

public import ReasLib.Optimization.Algorithms.ConditionalGradient.Basic

universe u

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Definition 13.1: the conditional-gradient problem `min {f x | x ∈ C}` has a nonempty convex
compact feasible set `C` in a normed real vector space `E`, an extended-real-valued convex objective
`f : E → (-∞, ∞]`, the feasibility condition `C ⊆ dom f`, an open effective domain `dom f`, and
differentiability of `f.toReal` on `dom f`. -/
#check (IsConditionalGradientProblem : (E → EReal) → Set E → Prop)

/- Definition 13.1: a conditional-gradient problem makes the objective `f` a proper
extended-real-valued function. -/
#check (IsConditionalGradientProblem.isProperExtendedRealFunction :
  ∀ {f : E → EReal} {C : Set E},
    IsConditionalGradientProblem f C → IsProperExtendedRealFunction f)

/- Definition 13.1: every feasible point lies in the interior of the effective domain of the
objective. -/
#check (IsConditionalGradientProblem.feasible_subset_interior_effective_domain :
  ∀ {f : E → EReal} {C : Set E},
    IsConditionalGradientProblem f C → C ⊆ interior (effective_domain f))

end
