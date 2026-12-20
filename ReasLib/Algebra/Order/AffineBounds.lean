/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Affine bounds in ordered fields

An inequality `x ≤ c + a * x` with `a < 1` gives the bound
`x ≤ c / (1 - a)`. This module also gives a bound for a cycle of three
inequalities by composing them into a single inequality of this form.

An affine expression with nonpositive offset and positive slope is positive
at some nonnegative input. A separate lemma removes an arbitrarily small
positive perturbation from the coefficient of a nonnegative factor.
-/

public section

namespace AffineBounds

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- If the coefficient `a` is strictly below one, the affine bound
`x ≤ c + a * x` gives `x ≤ c / (1 - a)`. -/
theorem le_div_one_sub_of_le_add_mul {x c a : F} (ha : a < 1)
    (hx : x ≤ c + a * x) : x ≤ c / (1 - a) := by
  apply (le_div_iff₀ (sub_pos.mpr ha)).2
  rw [mul_sub, mul_one, mul_comm x a]
  exact (sub_le_iff_le_add).2 hx

/-- Composing the three affine inequalities and absorbing the feedback bounds
`E` by the accumulated allowance divided by `1 - α * γ * β`. This requires
nonnegative `α` and `γ` and feedback coefficient strictly below one. -/
theorem le_div_one_sub_of_cycle
    {E B₀ D A C α γ β : F}
    (hE : E ≤ A + α * D)
    (hD : D ≤ γ * B₀)
    (hB : B₀ ≤ C + β * E)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hcontract : α * γ * β < 1) :
    E ≤ (A + α * γ * C) / (1 - α * γ * β) := by
  apply le_div_one_sub_of_le_add_mul hcontract
  calc
    E ≤ A + α * D := hE
    _ ≤ A + α * (γ * B₀) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hD hα)
    _ = A + (α * γ) * B₀ := by rw [mul_assoc]
    _ ≤ A + (α * γ) * (C + β * E) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hB (mul_nonneg hα hγ))
    _ = A + α * γ * C + (α * γ * β) * E := by ring

/-- For a nonpositive offset and a positive slope, the affine expression is
positive at some nonnegative input. -/
theorem exists_nonneg_pos_add_mul {a b : F} (ha : a ≤ 0) (hb : 0 < b) :
    ∃ t : F, 0 ≤ t ∧ 0 < a + t * b := by
  refine ⟨(-a) / b + 1, add_nonneg (div_nonneg (neg_nonneg.mpr ha) hb.le) zero_le_one, ?_⟩
  rw [add_mul, div_mul_cancel₀ _ hb.ne', one_mul, ← add_assoc, add_neg_cancel, zero_add]
  exact hb

end AffineBounds

/-- If `a ≤ (μ + ε) * r` for every positive `ε` and `r` is nonnegative,
then `a ≤ μ * r`. -/
theorem le_mul_of_forall_pos_add_mul {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {a μ r : F} (hr : 0 ≤ r) (h : ∀ ε > 0, a ≤ (μ + ε) * r) : a ≤ μ * r := by
  obtain hzero | hrpos := eq_or_lt_of_le hr
  · simpa [← hzero] using h 1 zero_lt_one
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    simpa [add_mul, div_mul_cancel₀ _ hrpos.ne'] using h (δ / r) (div_pos hδ hrpos)

end
