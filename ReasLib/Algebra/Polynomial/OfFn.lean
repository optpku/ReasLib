/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.OfFn

/-!
# Coefficients of a polynomial tabulated from a finite vector

For `v : Fin n → R`, the polynomial `Polynomial.ofFn n v` has coefficient `v j`
at each index `j < n` and coefficient zero at every index `j ≥ n`.
`Polynomial.coeff_ofFn` combines the two cases into a single formula for
coefficient lookup at an arbitrary natural index.
-/

public section

namespace Polynomial

variable {R : Type*} [Semiring R] [DecidableEq R]

/-- The coefficient of a polynomial tabulated from a finite vector is the vector entry
at an index within its length, and zero beyond that length. -/
theorem coeff_ofFn {n : ℕ} (v : Fin n → R) (j : ℕ) :
    (ofFn n v).coeff j = if h : j < n then v ⟨j, h⟩ else 0 := by
  by_cases h : j < n
  · rw [dite_eq_left h, ofFn_coeff_eq_val_of_lt v h]
  · rw [dite_eq_right h, ofFn_coeff_eq_zero_of_ge v (Nat.le_of_not_gt h)]

end Polynomial
