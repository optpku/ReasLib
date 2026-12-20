/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Int.Basic

/-!
# Prime divisors of integers greater than one

Every integer greater than one has a prime integer divisor. The lower bound implies
that the integer's natural absolute value exceeds one, so the prime-divisor theorem
in `ℤ` applies.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 1.6.
-/

public section

namespace Int

/-- If an integer is greater than one, it has a prime integer divisor. -/
theorem exists_prime_and_dvd_of_one_lt (n : ℤ) (hn : 1 < n) :
    ∃ p : ℤ, Prime p ∧ p ∣ n := by
  have hAbs : (1 : ℤ) < |n| := lt_of_lt_of_le hn (le_abs_self n)
  have hNatAbsGtOne : 1 < n.natAbs := by
    rwa [Int.abs_eq_natAbs, Nat.one_lt_cast] at hAbs
  exact Int.exists_prime_and_dvd (Nat.ne_of_gt hNatAbsGtOne)

end Int

end
