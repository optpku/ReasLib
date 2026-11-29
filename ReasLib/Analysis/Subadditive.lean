module

public import Mathlib.Analysis.Subadditive

public section

open Filter

namespace Subadditive

-- Proof sketch: use nonnegativity to get the uniform lower bound `0 ≤ a n / n`,
-- apply mathlib's owner theorem `Subadditive.tendsto_lim`, and unfold `Subadditive.lim`.
/-- For a nonnegative subadditive real sequence, the normalized sequence
`a n / n` converges to the infimum of its values over the positive indices. -/
theorem tendsto_div_eq_sInf_of_nonneg
    {a : ℕ → ℝ} (ha_nonneg : ∀ n : ℕ, 0 ≤ a n) (hsub : Subadditive a) :
    Tendsto (fun n : ℕ ↦ a n / n) atTop
      (nhds (sInf ((fun n : ℕ ↦ a n / n) '' Set.Ici 1))) := by
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ a n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (ha_nonneg n) (Nat.cast_nonneg n)
  simpa [Subadditive.lim] using hsub.tendsto_lim hbdd

end Subadditive
