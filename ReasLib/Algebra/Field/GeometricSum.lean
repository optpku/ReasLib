/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Basic.Real.Basic

/-!
# Finite geometric sums over the reals

For a real ratio `c ≠ 1`, `ReasLib.geometric_sum_closed_form` sums the powers
of `c` from exponent `0) through `n` and gives the quotient
`(1 - c ^ (n + 1)) / (1 - c)`.
-/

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
