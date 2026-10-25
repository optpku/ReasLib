/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Data.Set.Lattice

universe u v

@[expose] public section

variable {ι : Type v} {α : Type u}

/-- A nonempty intersection of a family of sets implies that every set in the family is nonempty. -/
theorem set_nonempty_of_nonempty_iInter {S : ι → Set α} (hinter : (⋂ i, S i).Nonempty) :
    ∀ i, (S i).Nonempty := by
  intro i
  rcases hinter with ⟨x, hx⟩
  exact ⟨x, (Set.mem_iInter.mp hx) i⟩
