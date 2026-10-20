module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import ReasLib.Analysis.Convex.Separation

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Theorem 2.11: strict separation theorem. A nonempty closed convex set in a real inner product
space and a point outside it can be strictly separated by a nonzero continuous linear functional. -/
#check (strict_separation_closed_convex_point :
  ∀ {C : Set E} {y : E}, C.Nonempty → IsClosed C → Convex ℝ C → y ∉ C →
    ∃ p : StrongDual ℝ E, p ≠ 0 ∧ ∃ α : ℝ, p y > α ∧ ∀ x ∈ C, p x ≤ α)

end
