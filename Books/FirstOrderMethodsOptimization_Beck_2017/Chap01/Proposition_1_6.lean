module

public import ReasLib.LinearAlgebra.Matrix.Representation

open scoped Matrix

/- Proposition 1.6: every linear map from `ℝ^{m × n}` to `ℝ^k` is given coordinatewise by
Frobenius pairings with a family of matrices. -/
#check (exists_matrix_trace_representation :
  ∀ {m n k : ℕ} (𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] (Fin k → ℝ)),
    ∃ A : Fin k → Matrix (Fin m) (Fin n) ℝ,
      ∀ X, 𝒜 X = fun r ↦ Matrix.trace ((A r)ᵀ * X))
