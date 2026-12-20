/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Nat.Init

/-!
# Induction starting at one

Ordinary induction on the positive natural numbers uses a base case at one
and a step from each index to its successor. The strong induction principle
allows the successor step to use all cases from one through the current index.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 0.3.
-/

@[expose] public section

namespace Nat

/-- A predicate true at one and preserved by every successor holds at every positive natural number. -/
theorem induction_from_one (P : ℕ → Prop) (h₁ : P 1)
    (hstep : ∀ n, P n → P (n + 1)) : ∀ n : ℕ, P (n + 1) := by
  intro n
  induction n with
  | zero =>
      simpa using h₁
  | succ n ih =>
      simpa [Nat.add_assoc] using hstep (n + 1) ih

/-- A predicate true at one holds at every positive natural number if truth on each interval
from one through a natural number implies truth at its successor. -/
theorem strong_induction_from_one (P : ℕ → Prop) (h₁ : P 1)
    (hstep : ∀ n, (∀ k, 1 ≤ k → k ≤ n → P k) → P (n + 1)) :
    ∀ n : ℕ, P (n + 1) := by
  -- Auxiliary: build the strong induction hypothesis up to `n + 1`.
  have haux : ∀ n, (∀ k, 1 ≤ k → k ≤ n + 1 → P k) := by
    intro n
    induction n with
    | zero =>
        intro k hk1 hk_le
        have hk : k = 1 := by
          exact Nat.le_antisymm hk_le hk1
        simpa [hk] using h₁
    | succ n ih =>
        intro k hk1 hk_le
        have hlt_or_eq : k < n + 2 ∨ k = n + 2 := Nat.lt_or_eq_of_le hk_le
        cases hlt_or_eq with
        | inl hlt =>
            have hk_le' : k ≤ n + 1 := by
              exact Nat.le_of_lt_succ hlt
            exact ih k hk1 hk_le'
        | inr hk_eq =>
            have hnext : P (n + 2) := by
              exact hstep (n + 1) ih
            simpa [hk_eq] using hnext
  intro n
  have h' := haux n
  exact h' (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_refl _)

end Nat
