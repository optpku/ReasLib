module

public import Mathlib.Data.Set.Operations

@[expose] public section

namespace Set

universe u

variable {Ω : Type u}

/-- The trace of a family `𝒜` on a set `A` consists of the restrictions of its members to the
subtype `A`, obtained by pulling each member back along `Subtype.val : A → Ω`. -/
def traceOn (𝒜 : Set (Set Ω)) (A : Set Ω) : Set (Set A) :=
  Set.preimage (Subtype.val : A → Ω) '' 𝒜

/-- A subset of `A` belongs to the trace of `𝒜` on `A` exactly when it is the restriction of some
member of `𝒜` to `A`. -/
theorem mem_traceOn_iff {𝒜 : Set (Set Ω)} {A : Set Ω} {s : Set A} :
    s ∈ traceOn 𝒜 A ↔ ∃ t ∈ 𝒜, s = Subtype.val ⁻¹' t := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩

end Set
