module

public import Mathlib.Data.Int.Basic

public section

namespace ReasLib.NumberTheory.Diophantine

/-- The quotient and remainder of `4 * n` modulo `7` provide nonnegative
coefficients for `7` and `9` when `n > 40` and `n ≠ 47`. -/
lemma sevenNineResidueWitness {n : ℤ} (hn : 40 < n) (hne : n ≠ 47) :
    0 ≤ 9 * ((4 * n) / 7) - 5 * n ∧
      0 ≤ (4 * n) % 7 ∧
        n = 7 * (9 * ((4 * n) / 7) - 5 * n) + 9 * ((4 * n) % 7) := by
  constructor
  · by_cases hr : (4 * n) % 7 = 6
    · omega
    · omega
  · constructor
    · omega
    · omega

/-- Every integer greater than `40`, other than `47`, is a nonnegative
combination of `7` and `9`. -/
lemma existsNonnegSevenNineDecompositionOfGtFortyOfNe {n : ℤ}
    (hn : 40 < n) (hne : n ≠ 47) :
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ n = 7 * a + 9 * b := by
  obtain ⟨ha, hb, hab⟩ := sevenNineResidueWitness hn hne
  exact ⟨9 * ((4 * n) / 7) - 5 * n, (4 * n) % 7, ha, hb, hab⟩

/-- An integer greater than `40` with no nonnegative decomposition using `7`
and `9` must equal `47`. -/
theorem eqFortySevenOfGtFortyAndNotExistsNonnegSevenNineDecomposition
    {n : ℤ} (hn : 40 < n)
    (hdecomp : ¬ ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ n = 7 * a + 9 * b) :
    n = 47 := by
  by_contra hne
  exact hdecomp (existsNonnegSevenNineDecompositionOfGtFortyOfNe hn hne)

end ReasLib.NumberTheory.Diophantine

end
