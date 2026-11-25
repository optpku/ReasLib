module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

@[expose] public section

open scoped InnerProductSpace

universe u

namespace Set

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal set of a subset of a real inner product space consists of the vectors
orthogonal to every point of the subset. -/
def orthogonalSet (C : Set E) : Set E :=
  {u | ∀ x ∈ C, ⟪x, u⟫_ℝ = 0}

scoped notation:max C "^⊥" => Set.orthogonalSet C

-- Proof sketch: unfold `orthogonalSet` and simplify the defining predicate.
/-- Membership in the orthogonal set means being orthogonal to every point of the original set. -/
theorem mem_orthogonalSet {C : Set E} {u : E} :
    u ∈ orthogonalSet C ↔ ∀ x ∈ C, ⟪x, u⟫_ℝ = 0 := by
  -- Unfold the defining set to expose the pointwise orthogonality condition.
  simp [orthogonalSet]

/-- The orthogonal set of a real submodule is the carrier of its orthogonal complement. -/
theorem orthogonalSet_eq_submodule_orthogonal (C : Submodule ℝ E) :
    orthogonalSet (C : Set E) = (Cᗮ : Set E) := by
  ext u
  exact mem_orthogonalSet.trans (C.mem_orthogonal u).symm

end Set
