module

public import ReasLib.Analysis.Order.NonnegativeOrthant

@[expose] public section

section

variable (n : ℕ)

/- Definition 1.21 (core/canonical): the nonnegative orthant `ℝ^n_+` is the principal upper set
`Set.Ici 0` in the pointwise order on `Fin n → ℝ`. -/
#check (Set.Ici (0 : Fin n → ℝ))

/- Definition 1.21: Membership in the nonnegative orthant means that every coordinate is nonnegative. -/
#check (mem_nonnegativeOrthant_iff : ∀ (n : ℕ) {x : Fin n → ℝ}, x ∈ Set.Ici (0 : Fin n → ℝ) ↔ ∀ i, 0 ≤ x i)

end
