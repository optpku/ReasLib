/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order

/-!
# Intersections of families of sets

`Set.biInter` intersects the sets in an indexed family over a specified subset of
the index type. A point in an indexed intersection belongs to every member of
the family, so a nonempty intersection implies that each member is nonempty.
-/

universe u v

@[expose] public section

/-- The bounded intersection of a set-valued family `𝒮` over `X` is the common-value set
of all `𝒮 x` with `x ∈ X`. -/
def Set.biInter {α : Type u} {β : Type v} (𝒮 : α → Set β) (X : Set α) : Set β :=
  ⋂ x ∈ X, 𝒮 x

variable {ι : Type v} {α : Type u}

/-- A nonempty intersection of a family of sets implies that every set in the family is nonempty. -/
theorem set_nonempty_of_nonempty_iInter {S : ι → Set α} (hinter : (⋂ i, S i).Nonempty) :
    ∀ i, (S i).Nonempty := by
  intro i
  rcases hinter with ⟨x, hx⟩
  exact ⟨x, (Set.mem_iInter.mp hx) i⟩
