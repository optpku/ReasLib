/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Data.Set.Function

@[expose] public section

namespace ReasLib

/-- A subset of a product is the graph of a total function exactly when each first
coordinate has a unique second coordinate in the subset. -/
theorem exists_eq_range_graph_iff {α β : Type*} (S : Set (α × β)) :
    (∃ f : α → β, S = Set.range (fun x => (x, f x))) ↔
      ∀ x : α, ∃! y : β, (x, y) ∈ S := by
  constructor
  · rintro ⟨f, rfl⟩ x
    refine ⟨f x, ⟨x, rfl⟩, ?_⟩
    intro y hy
    rcases hy with ⟨x', hx'⟩
    have hx : x' = x := by
      simpa using congrArg Prod.fst hx'
    have hy' : f x' = y := by
      simpa using congrArg Prod.snd hx'
    simpa [hx] using hy'.symm
  · intro h
    classical
    let f : α → β := fun x => Classical.choose (ExistsUnique.exists (h x))
    have hf_mem : ∀ x : α, (x, f x) ∈ S := by
      intro x
      exact Classical.choose_spec (ExistsUnique.exists (h x))
    have hf_unique : ∀ (x : α) (y : β), (x, y) ∈ S → y = f x := by
      intro x y hy
      exact (h x).unique hy (hf_mem x)
    refine ⟨f, Set.Subset.antisymm ?_ ?_⟩
    · rintro ⟨x, y⟩ hxy
      refine ⟨x, ?_⟩
      dsimp [f]
      exact Prod.ext rfl (hf_unique x y hxy).symm
    · intro p hp
      rcases hp with ⟨x, hx⟩
      rw [← hx]
      exact hf_mem x

end ReasLib

end
