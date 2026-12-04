/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Algebra.Order.Archimedean.Defs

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
