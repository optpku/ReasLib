module

public import ReasLib.Optimization.Constraints.ExposedFace

@[expose] public section

variable {n : ℕ}

/-- The real dot-product level set `v^T x = rhs` with integer normal `v` and rational level
`rhs`, both interpreted over the reals. -/
abbrev integer_hyperplane
    (v : Fin n → ℤ)
    (rhs : ℚ) : Set (Fin n → ℝ) :=
  linear_hyperplane (Int.cast ∘ v) (rhs : ℝ)
