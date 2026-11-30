module

public import Mathlib.Algebra.Polynomial.OfFn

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
