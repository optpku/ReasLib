module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.EReal.Basic
public import ReasLib.Analysis.Convex.Function

-- Declarations for this item will be appended below by the statement pipeline.

@[expose] public section

universe u

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/- Definition 2.6: an extended-real-valued function is convex when its real epigraph
is a convex subset of `E × ℝ`. -/
#check (is_convex_function : (E → EReal) → Prop)

/- Definition 2.6: the predicate `is_convex_function` is equivalent to convexity of the real epigraph
`{(x, r) | f x ≤ r}`. -/
#check (is_convex_function_iff_convex_real_epigraph :
  ∀ f : E → EReal, is_convex_function f ↔ Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})

end
