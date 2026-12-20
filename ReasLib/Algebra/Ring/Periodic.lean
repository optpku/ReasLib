/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Int.ModEq

/-!
# Periodicity and integer congruence

For a natural number `n`, an integer-indexed function has period `n` exactly when
it is constant on each congruence class modulo `n`. Periodicity gives invariance
under shifts by any integer multiple of `n`, and constancy on congruence classes
gives invariance under the shift by `n` itself.
-/

public section

universe u

namespace Function

variable {α : Type u}

/-- An integer-periodic sequence takes equal values on congruent indices modulo its period. -/
theorem Periodic.eq_of_int_modEq {n : ℕ} {t : ℤ → α} (h : Periodic t (n : ℤ))
    {i j : ℤ} (hij : i ≡ j [ZMOD n]) : t i = t j := by
  -- Rewrite the congruence as an integer shift by a multiple of the period.
  rcases Int.modEq_iff_add_fac.mp hij with ⟨m, rfl⟩
  -- Periodicity along integer multiples reduces the shifted value back to `t i`.
  simpa [mul_comm] using (h.int_mul m i).symm

/-- A sequence whose values agree on every congruence class modulo `n` is `n`-periodic. -/
theorem periodic_of_int_modEq {n : ℕ} {t : ℤ → α}
    (h : ∀ i j, i ≡ j [ZMOD n] → t i = t j) : Periodic t (n : ℤ) := by
  intro i
  -- One period shift preserves the residue class modulo `n`.
  have hshift : i + n ≡ i [ZMOD n] := by
    exact Int.add_modEq_right (a := i) (n := (n : ℤ))
  exact h (i + n) i hshift

/-- An integer-indexed function is `n`-periodic exactly when its values agree on every
congruence class modulo `n`. -/
theorem periodic_iff_int_modEq {n : ℕ} {t : ℤ → α} :
    Periodic t (n : ℤ) ↔ ∀ i j, i ≡ j [ZMOD n] → t i = t j := by
  constructor
  · intro h i j hij
    exact h.eq_of_int_modEq hij
  · intro h
    exact periodic_of_int_modEq h

end Function
