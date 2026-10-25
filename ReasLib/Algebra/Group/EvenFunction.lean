/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Algebra.Group.EvenFunction

@[expose] public section

/-- A function on a type with negation is even exactly when its value at every point
equals its value at the negated point. -/
theorem Function.even_iff_forall_eq_neg {α β : Type*} [Neg α] (f : α → β) :
    Function.Even f ↔ ∀ x, f x = f (-x) := by
  constructor
  · intro hf x
    exact (hf x).symm
  · intro hf x
    exact (hf x).symm

end
