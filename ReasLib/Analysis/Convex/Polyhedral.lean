module

public import Mathlib.Analysis.InnerProductSpace.Defs

@[expose] public section

open scoped RealInnerProductSpace

namespace Set

/-- A set is polyhedral when finitely many continuous linear inequalities cut it out. -/
def IsPolyhedral {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) : Prop :=
  ∃ n : ℕ, ∃ a : Fin n → E, ∃ b : Fin n → ℝ,
    C = {z | ∀ i, inner ℝ (a i) z ≤ b i}

/-- The finite-halfspace presentation of a polyhedral set. -/
theorem isPolyhedral_iff {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} :
    IsPolyhedral C ↔
      ∃ n : ℕ, ∃ a : Fin n → E, ∃ b : Fin n → ℝ,
        C = {z | ∀ i, inner ℝ (a i) z ≤ b i} := by
  -- Unfolding the predicate exposes exactly the stated halfspace presentation.
  rfl

end Set
