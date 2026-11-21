module

public import Mathlib.RingTheory.Int.Basic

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
