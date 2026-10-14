module

public import ReasLib.Analysis.Convex.Cone

@[expose] public section

universe u

variable {E : Type u} [SMul ℝ E] {S : Set E}

/- Definition 2.11: a subset of a type with a real scalar action is a cone when it is closed
under multiplication by nonnegative real scalars. -/
#check (IsCone : Set E → Prop)

/- Definition 2.11: a set is a cone exactly when every nonnegative scalar multiple of each of
its points remains in the set. -/
#check (isCone_iff_smul_mem : IsCone S ↔ ∀ ⦃a : ℝ⦄, 0 ≤ a → ∀ ⦃x : E⦄, x ∈ S → a • x ∈ S)
