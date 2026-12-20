/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunxi Duan, Zaiwen Wen, Ziyu Wang, Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order

/-!
# Selecting from and simplifying indexed unions

For a family of points in an indexed union, one can choose an index of a
member set containing each point. A finite union is unchanged by deleting
empty members. In an indexed union with a fixed member, replacing each empty
member by that fixed member also preserves the union.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 6 and 9.
* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 4.9.
-/

public section

/-- If every `x i` belongs to the union of the sets `C j`, there is a family of indices
selecting a set containing each `x i`. -/
lemma Set.exists_index_family_of_mem_iUnion {α ι I : Type*} {C : I → Set α}
    {x : ι → α} (hx : ∀ i, x i ∈ ⋃ j, C j) :
    ∃ f : ι → I, ∀ i, x i ∈ C (f i) :=
  Classical.skolem.mp fun i => Set.mem_iUnion.1 (hx i)

/-- Removing empty members from a finite family of sets preserves its union. -/
lemma Set.iUnion_filter_nonempty_eq_iUnion
    {α ι : Type*} (s : Finset ι)
    (P : ι → Set α)
    [DecidablePred fun i ↦ (P i).Nonempty] :
    (⋃ i ∈ s.filter (fun i ↦ (P i).Nonempty), P i) = ⋃ i ∈ s, P i := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨hi, hxi⟩
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨(Finset.mem_filter.1 hi).1, hxi⟩⟩
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨hi, hxi⟩
    have hnonempty : (P i).Nonempty := ⟨x, hxi⟩
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨Finset.mem_filter.2 ⟨hi, hnonempty⟩, hxi⟩⟩

/-- Replace empty members of an indexed family by a fixed member without changing the union. -/
lemma Set.iUnion_replace_empty_eq {ι α : Type*}
    (C : ι → Set α) (i0 : ι)
    [DecidablePred fun i => (C i).Nonempty] :
    (⋃ i, (if (C i).Nonempty then C i else C i0)) = ⋃ i, C i := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hx⟩
    by_cases hCi : (C i).Nonempty
    · have hx' : x ∈ C i := by
        simpa [hCi] using hx
      exact Set.mem_iUnion.2 ⟨i, hx'⟩
    · have hx' : x ∈ C i0 := by
        simpa [hCi] using hx
      exact Set.mem_iUnion.2 ⟨i0, hx'⟩
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hx⟩
    have hCi : (C i).Nonempty := ⟨x, hx⟩
    exact Set.mem_iUnion.2 ⟨i, by simpa [hCi] using hx⟩
