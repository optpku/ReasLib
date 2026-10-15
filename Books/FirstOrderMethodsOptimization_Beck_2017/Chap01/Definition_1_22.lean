module


public import ReasLib.Analysis.Order.PositiveOrthant

@[expose] public section

/- Definition 1.22: The positive orthant `ℝ^n_{++}` is the subset of `ℝ^n` consisting of the vectors whose coordinates are all strictly positive. -/
#check (positiveOrthant : (n : ℕ) → Set (Fin n → ℝ))

/- Definition 1.22: A vector belongs to the positive orthant exactly when each of its coordinates is positive. -/
#check (mem_positiveOrthant_iff : ∀ (n : ℕ) {x : Fin n → ℝ}, x ∈ positiveOrthant n ↔ ∀ i, 0 < x i)
