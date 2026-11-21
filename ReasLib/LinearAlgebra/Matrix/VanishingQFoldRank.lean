module

public import Mathlib.LinearAlgebra.Matrix.Rank

open scoped BigOperators

public section

namespace Matrix

variable {K : Type*} [Field K] {q n m : ℕ}

/-- If the sum of the `q`-fold column products vanishes for every `q`-tuple of
row indices, and `K` contains an element whose `q`-th power is `-1`, then the
rank of the matrix is at most half its width. -/
theorem rank_le_half_width_of_vanishing_qfold_column_products
    (A : Matrix (Fin n) (Fin m) K) (hq : 1 < q) (hω : ∃ ω : K, ω ^ q = -1)
    (hvanish : ∀ rows : Fin q → Fin n, ∑ j, ∏ t, A (rows t) j = 0) :
    A.rank ≤ m / 2 := sorry

end Matrix
