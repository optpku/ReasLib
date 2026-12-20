/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Logic.Function.Iterate

/-!
# Recognizing positive iterates of a function

A family of endomaps agrees with the positive iterates of `ψ` if its term at
index one is `ψ` and each subsequent term is obtained by composing on the left
with `ψ`. The lemma applies to recurrences specified only at positive indices.
-/

public section

universe u

namespace Function

/-- If a family of endomaps starts at `ψZ 1 = ψ` and advances by left composition with `ψ`
at positive indices, then its term at `m + 1` equals the `(m + 1)`-fold iterate of `ψ`
for every natural number `m`. -/
private lemma iterate_eq_of_one_of_succ_aux
    {α : Type u} (ψ : α → α) (ψZ : ℕ → α → α) (h_base : ψZ 1 = ψ)
    (h_step : ∀ n : ℕ, 1 ≤ n → ψZ (n + 1) = ψ ∘ ψZ n) :
    ∀ m : ℕ, ψ^[m + 1] = ψZ (m + 1) := by
  intro m
  induction m with
  | zero =>
      calc
        ψ^[0 + 1] = ψ := iterate_one ψ
        _ = ψZ 1 := h_base.symm
  | succ m ih =>
      -- The iterates and the family advance by the same left composition.
      calc
        ψ^[m.succ + 1] = ψ ∘ ψ^[m + 1] :=
          iterate_succ' (f := ψ) (n := m + 1)
        _ = ψ ∘ ψZ (m + 1) := by rw [ih]
        _ = ψZ (m + 1 + 1) := (h_step (m + 1) (Nat.succ_le_succ (Nat.zero_le m))).symm
        _ = ψZ (m.succ + 1) := rfl

/-- If a family of endomaps has first term `ψZ 1 = ψ` and satisfies
`ψZ (n + 1) = ψ ∘ ψZ n` for every positive `n`, then `ψ^[n] = ψZ n` for every
positive `n`. -/
theorem iterate_eq_of_one_of_succ
    {α : Type u} (ψ : α → α) (ψZ : ℕ → α → α) (h_base : ψZ 1 = ψ)
    (h_step : ∀ n : ℕ, 1 ≤ n → ψZ (n + 1) = ψ ∘ ψZ n) :
    ∀ n : ℕ, 1 ≤ n → ψ^[n] = ψZ n := by
  intro n hn
  -- Every positive index is a successor.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact iterate_eq_of_one_of_succ_aux ψ ψZ h_base h_step m

end Function

end
