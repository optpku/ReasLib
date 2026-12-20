/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.GRewrite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-! # A logarithmic lower bound for Euler’s totient -/

public section

open Finset Real Nat Prime

/-- Bound the loss in passing from an integer to its totient by counting its distinct
prime factors and telescoping the Euler product. -/
lemma Nat.le_totient_mul_log {n} (h : 0 < n) : n ≤ φ n * (2 * Real.log n + 1) := by
  have A (S : Finset ℕ) : ∀ a, (∀ p ∈ S, a < p) → a / (a + #S) ≤ ∏ p ∈ S, (1 - (p : ℚ)⁻¹) :=
    S.induction_on_min (by simp; bound) fun b S m i a h ↦ by
    obtain ⟨_, rfl⟩ := (h b (by simp)).dest
    grw [prod_insert, ← i _ m] <;> simp [field, (m _).mt] <;> nlinarith
  grw [← (pow_card_le_prod _ _ 2 _).trans (le_of_dvd h n.prod_primeFactors_dvd), ← Rat.cast_natCast
    (φ _), totient_eq_mul_prod_factors, ← A _ 1] <;> simp +contextual [field, one_lt, two_le]
  nlinarith [log_two_gt_d9]

end
