module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

open Matrix

@[expose] public section

namespace Matrix

variable {n : ℕ}

/-- A real square matrix is strictly positive diagonal if it equals `Matrix.diagonal d`
for a vector `d` with strictly positive entries. -/
def IsPositiveDefiniteDiagonalMatrix (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ d : Fin n → ℝ, M = Matrix.diagonal d ∧ ∀ i : Fin n, 0 < d i

/-- A real diagonal matrix with strictly positive entries is Hermitian. -/
theorem IsPositiveDefiniteDiagonalMatrix.isHermitian {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPositiveDefiniteDiagonalMatrix M) : M.IsHermitian := by
  rcases hM with ⟨d, rfl, _⟩
  exact Matrix.isHermitian_diagonal d

/-- A real diagonal matrix with strictly positive entries is positive definite. -/
theorem IsPositiveDefiniteDiagonalMatrix.posDef {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPositiveDefiniteDiagonalMatrix M) : M.PosDef := by
  rcases hM with ⟨d, rfl, hd⟩
  exact Matrix.PosDef.diagonal hd

end Matrix
