/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Order.Interval.Set.OrdConnected

@[expose] public section

/-- A subset of a partial order is order-connected exactly when it contains every closed interval
between two of its strictly ordered points. -/
theorem Set.forall_Icc_subset_of_lt_iff_ordConnected
    {α : Type*} [PartialOrder α] (X : Set α) :
    (∀ ⦃x y : α⦄, x ∈ X → y ∈ X → x < y → Set.Icc x y ⊆ X) ↔
      Set.OrdConnected X := by
  constructor
  · intro h
    apply (Set.ordConnected_iff).2
    intro x hx y hy hxy
    rcases lt_or_eq_of_le hxy with hlt | hEq
    · exact h hx hy hlt
    · subst hEq
      intro z hz
      have hz' : z = x := by
        exact le_antisymm hz.2 hz.1
      simpa [hz'] using hx
  · intro hOrd x y hx hy hxy
    exact hOrd.out hx hy

end
