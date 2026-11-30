module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace ReasLib

/-- The sum of the powers of a real number different from one, from exponent zero through
exponent `n`, is the quotient of one minus its next power by one minus that number. -/
theorem geometric_sum_closed_form {c : ℝ} (hc : c ≠ 1) (n : ℕ) :
    (Finset.sum (Finset.range (n + 1)) fun i => c ^ i) = (1 - c ^ (n + 1)) / (1 - c) := by
  calc
    (Finset.sum (Finset.range (n + 1)) fun i => c ^ i)
        = (c ^ (n + 1) - 1) / (c - 1) := by
            simpa using (geom_sum_eq (x := c) hc (n + 1))
    _ = (1 - c ^ (n + 1)) / (1 - c) := by
            simpa only [neg_sub] using
              (neg_div_neg_eq (c ^ (n + 1) - 1) (c - 1)).symm

end ReasLib
