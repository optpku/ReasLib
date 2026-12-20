/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Logic.Encodable.Lattice

/-!
# Reindexing disjoint unions by the natural numbers

An encodable index type lets us turn a pairwise disjoint family of sets into a
sequence with the same union. The sequence uses the empty set at unused codes.
If the original sets and the empty set belong to a prescribed collection, every
term of the sequence also belongs to that collection.
-/

public section

open Set

namespace Encodable

variable {Ω : Type*}

/-- A pairwise disjoint family of members of `A` indexed by an encodable type can be
reindexed by `ℕ` with the same union. Unused codes are assigned the empty set, which
must belong to `A`. -/
lemma exists_nat_reindex_pairwiseDisjoint {A : Set (Set Ω)} {β : Type*} [encoding : Encodable β]
    (hEmpty : (∅ : Set Ω) ∈ A) (t : β → Set Ω) (ht_mem : ∀ b, t b ∈ A)
    (ht_disj : Pairwise fun a b ↦ Disjoint (t a) (t b)) :
    ∃ d : ℕ → Set Ω, (∀ n, d n ∈ A) ∧
      Pairwise (fun i j ↦ Disjoint (d i) (d j)) ∧ (⋃ n, d n) = ⋃ b, t b := by
  let d : ℕ → Set Ω := fun n ↦ ⋃ b ∈ Encodable.decode₂ β n, t b
  refine ⟨d, ?_, ?_, ?_⟩
  · intro n
    -- Each decoded layer is either empty or exactly one original atom.
    simpa [d] using
      (Encodable.iUnion_decode₂_cases (f := t) (C := fun s ↦ s ∈ A) hEmpty ht_mem (n := n))
  · -- Distinct codes decode to disjoint original atoms.
    have hd : Pairwise (Function.onFun Disjoint d) := by
      simpa [d] using Encodable.iUnion_decode₂_disjoint_on (f := t) ht_disj
    simpa [Function.onFun] using hd
  · -- The decoded `ℕ`-family covers exactly the original encodable family.
    simpa [d] using (Encodable.iUnion_decode₂ (f := t))

end Encodable
