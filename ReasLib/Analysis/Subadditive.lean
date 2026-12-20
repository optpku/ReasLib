/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Subadditive

/-!
# Fekete's lemma for nonnegative sequences

For a nonnegative subadditive real sequence `a`, the normalized terms
`a n / n` converge to their infimum over the positive indices.
Nonnegativity supplies the lower bound required by the general
subadditive limit theorem.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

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
