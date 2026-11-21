module

public import Mathlib.RingTheory.Int.Basic

public section

namespace ReasLib.IntGCD

/- EXACT_SOURCE_LABEL: Books/IntegerProgramming_Conforti_2014/Integer/Chapters/Chap01/section_1_6/ch1_sec1_6_theorem_1_16.lean -/
/-- For integers `a`, `b`, and `c`, the equation `a * x + b * y = c` has an
integer solution exactly when the integer gcd of `a` and `b` divides `c`. -/
theorem existsMulAddMulEq_iff_intGcdDvd (a b c : ℤ) :
    (∃ x y : ℤ, a * x + b * y = c) ↔ ((Int.gcd a b : ℤ) ∣ c) := by
  simpa [Int.coe_gcd, eq_comm] using
    ((gcd_dvd_iff_exists a b : gcd a b ∣ c ↔ ∃ x y, c = a * x + b * y)).symm

/-- For integers `a` and `b` with `(a, b) ≠ (0, 0)`, the positive values represented by
an integer linear combination form a set of natural numbers with least element `Int.gcd a b`.
The set is `{n : ℕ | 0 < n ∧ ∃ x y : ℤ, (n : ℤ) = a * x + b * y}`. -/
theorem gcd_isLeast_positiveLinearCombination
    (a b : ℤ)
    (h_nonzero : (a, b) ≠ (0, 0)) :
    IsLeast {n : ℕ | 0 < n ∧ ∃ x y : ℤ, (n : ℤ) = a * x + b * y} (Int.gcd a b) := by
  have h_coordinate : a ≠ 0 ∨ b ≠ 0 := by
    by_cases ha : a = 0
    · right
      intro hb
      apply h_nonzero
      rw [ha, hb]
    · exact Or.inl ha
  have h_gcd_pos : 0 < Int.gcd a b := Int.gcd_pos_iff.mpr h_coordinate
  simp_rw [← Int.gcd_dvd_iff]
  constructor
  · exact ⟨h_gcd_pos, dvd_refl (Int.gcd a b)⟩
  · simp only [lowerBounds, Set.mem_setOf_eq, and_imp]
    exact fun n hn_pos hn_dvd ↦ Nat.le_of_dvd hn_pos hn_dvd

end ReasLib.IntGCD

end
