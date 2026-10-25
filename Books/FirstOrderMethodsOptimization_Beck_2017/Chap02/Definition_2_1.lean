module


public import Mathlib.Data.EReal.Basic
public import ReasLib.Analysis.Convex.EffectiveDomain

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u}

/- Definition 2.1: The effective domain of an extended real-valued function is the set of points
where its value is strictly below `+∞`. -/
#check (_root_.effective_domain : (E → EReal) → Set E)

#check (_root_.mem_effective_domain :
  ∀ {f : E → EReal} {x : E}, x ∈ effective_domain f ↔ f x < ⊤)

end
