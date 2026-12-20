/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Min Cui, Qiming Dai, Shu Miao, Wanli Ma, Yi Yuan, Zichen Wang, Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Order-connected sets

A subset of a partial order is order-connected exactly when it contains the
whole closed interval between every strictly ordered pair of its points. In a
linear order, the corresponding criterion for an order-connected set with at
least two distinct points can be phrased in terms of all points strictly
between its members.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 1.4.
-/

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


/-- For a linearly ordered type, an order-connected set containing two distinct points
is equivalent to containing every point strictly between any two of its members. -/
theorem Set.ordConnected_iff_two_points_and_between
    {α : Type*} [LinearOrder α] (I : Set α) :
    (Set.OrdConnected I ∧ ∃ a c, a ≠ c ∧ a ∈ I ∧ c ∈ I) ↔
      (∃ a c, a ≠ c ∧ a ∈ I ∧ c ∈ I) ∧
        (∀ {a c b}, a ∈ I → c ∈ I → a < b → b < c → b ∈ I) := by
  constructor
  · rintro ⟨hconn, hex⟩
    refine ⟨hex, ?_⟩
    intro a c b ha hc hab hbc
    have hmem : b ∈ Set.Icc a c := ⟨le_of_lt hab, le_of_lt hbc⟩
    exact hconn.out ha hc hmem
  · rintro ⟨hex, hbetween⟩
    refine ⟨?_, hex⟩
    refine ⟨?_⟩
    intro a ha c hc b hb
    rcases lt_or_eq_of_le hb.1 with hlt | rfl
    · rcases lt_or_eq_of_le hb.2 with hlt' | rfl
      · exact hbetween ha hc hlt hlt'
      · simpa using hc
    · simpa using ha

end
