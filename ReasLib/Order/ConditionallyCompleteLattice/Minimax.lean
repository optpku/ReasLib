/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# The minimax inequality in a conditionally complete lattice

For a function of two nonempty index types, the supremum over the second index of
the infimum over the first is at most the infimum over the first index of the
supremum over the second. The infimum slices must be bounded below and the
supremum slices bounded above.
-/

@[expose] public section

universe u v w

/-- For a conditionally complete lattice, if every `x`-slice of
`F : Q₁ → Q₂ → α` is bounded below and every `u`-slice is bounded above,
then the indexed supremum of the indexed infima is below the indexed infimum
of the indexed suprema. -/
theorem iSup_iInf_le_iInf_iSup_of_bdd
    {Q₁ : Type u} {Q₂ : Type v} {α : Type w} [ConditionallyCompleteLattice α]
    [Nonempty Q₁] [Nonempty Q₂] (F : Q₁ → Q₂ → α)
    (hbelow : ∀ u, BddBelow (Set.range fun x ↦ F x u))
    (habove : ∀ x, BddAbove (Set.range (F x))) :
    (⨆ u, ⨅ x, F x u) ≤ ⨅ x, ⨆ u, F x u := by
  refine ciSup_le fun u ↦ ?_
  refine le_ciInf fun x ↦ ?_
  exact (ciInf_le (hbelow u) x).trans (le_ciSup (habove x) u)
