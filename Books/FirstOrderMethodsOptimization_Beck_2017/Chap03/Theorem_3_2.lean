module
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

public import ReasLib.Analysis.Convex.Separation

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Theorem 3.2: supporting hyperplane theorem. A nonempty convex set and a point outside its
interior admit a nonzero continuous linear functional whose value on the set is bounded above by
its value at the point. -/
#check (supporting_hyperplane_of_not_mem_interior :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {y : E}, C.Nonempty → Convex ℝ C → y ∉ interior C →
    ∃ p : StrongDual ℝ E, p ≠ 0 ∧ ∀ x ∈ C, p x ≤ p y)

end
