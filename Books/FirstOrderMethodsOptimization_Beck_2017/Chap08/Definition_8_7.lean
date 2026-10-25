module

import ReasLib.Analysis.Convex.Subdifferential.Basic

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Definition 8.7: a subgradient selection for `f` on `C` is a deterministic rule assigning to
each `x ∈ C` a chosen subgradient `f'(x) ∈ ∂ f(x)`, that is, a function `C → E*` whose value at
every feasible point belongs to the subdifferential of `f` at that point. -/
#check (_root_.SubgradientSelection : (E → EReal) → Set E → Type u)

#check (_root_.SubgradientSelection.toFun :
  {f : E → EReal} → {C : Set E} → SubgradientSelection f C → C → Module.Dual ℝ E)

#check (_root_.SubgradientSelection.mem_subdifferential :
  {f : E → EReal} → {C : Set E} → (s : SubgradientSelection f C) →
    ∀ x : C, s.toFun x ∈ subdifferential f x.1)

#check (_root_.SubgradientSelection.eval :
  {f : E → EReal} → {C : Set E} → SubgradientSelection f C → C → Module.Dual ℝ E)

end
