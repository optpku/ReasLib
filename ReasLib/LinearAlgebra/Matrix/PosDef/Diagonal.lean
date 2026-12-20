/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-!
# Real diagonal matrices with positive entries

`Matrix.IsPositiveDefiniteDiagonalMatrix` expresses that a real square matrix is
diagonal with strictly positive diagonal entries. The module proves that such a matrix
is Hermitian and positive definite.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 7.
-/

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
