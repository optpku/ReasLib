/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Data/Finset/Card.lean
-/

module

public import Mathlib.Data.Finset.Card

/-! # Singletons in a finite set with a specified member
-/

@[expose] public section

theorem Finset.card_eq_one_iff_of_mem {α : Type*} {s : Finset α} {x : α} (hx : x ∈ s) :
    s.card = 1 ↔ s = {x} := by rw [card_eq_one]; grind
