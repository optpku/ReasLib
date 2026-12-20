/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Archimedean bounds for multiples

If all natural multiples of an element in a linearly ordered Archimedean
additive monoid have a common upper bound, the element is nonpositive.
A positive element would have a multiple exceeding that bound.

Over the reals, an affine function with negative slope takes a value below
`1` at some natural multiple of any positive natural stride.
-/

public section

/-- An element of an Archimedean ordered additive monoid is nonpositive if its
natural multiples are bounded above. -/
theorem nonpos_of_forall_nsmul_le {A : Type*} [AddCommMonoid A] [LinearOrder A]
    [AddLeftStrictMono A] [Archimedean A] (a C : A) (h : ∀ n : ℕ, n • a ≤ C) :
    a ≤ 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := exists_lt_nsmul (lt_of_not_ge ha) C
  exact (not_lt_of_ge (h n)) hn

/-- An affine function with negative slope `b` falls below `1` at some natural multiple
of any positive natural stride `D`. -/
lemma exists_nat_cutViolation_of_negativeSlope
    {a b : ℝ} {D : ℕ}
    (hb : b < 0)
    (hD : 0 < D) :
    ∃ M : ℕ, a + b * (((M * D : ℕ) : ℝ)) < 1 := by
  have hstep : 0 < (D : ℝ) * (-b) := by
    have hb' : 0 < -b := by
      linarith
    exact mul_pos (by exact_mod_cast hD) hb'
  obtain ⟨M, hM⟩ := exists_nat_gt ((a - 1) / ((D : ℝ) * (-b)))
  refine ⟨M, ?_⟩
  have hM' : ((a - 1) / ((D : ℝ) * (-b))) < (M : ℝ) := by
    exact_mod_cast hM
  have hbound : a - 1 < (((M * D : ℕ) : ℝ)) * (-b) := by
    have hbound' : a - 1 < (M : ℝ) * ((D : ℝ) * (-b)) := by
      exact (div_lt_iff₀ hstep).mp hM'
    simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using hbound'
  nlinarith
