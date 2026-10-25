/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Topology.Connected.Basic

@[expose] public section

/-- A topological space has a separation into disjoint nonempty open sets exactly when its
universal set is not preconnected. -/
theorem exists_open_separation_iff_not_isPreconnected_univ
    (Y : Type*) [TopologicalSpace Y] :
    (∃ V W : Set Y, IsOpen V ∧ IsOpen W ∧ V.Nonempty ∧ W.Nonempty ∧ Disjoint V W ∧
      V ∪ W = Set.univ) ↔ ¬ IsPreconnected (Set.univ : Set Y) := by
  constructor
  · intro h hpre
    rcases h with ⟨V, W, hVopen, hWopen, hVnonempty, hWnonempty, hdisj, hUnion⟩
    have hsub : (Set.univ : Set Y) ⊆ V ∪ W := by
      intro x hx
      have hUnion' : (Set.univ : Set Y) = V ∪ W := by
        symm
        exact hUnion
      simpa [hUnion'] using hx
    have hVnonempty' : ((Set.univ : Set Y) ∩ V).Nonempty := by
      simpa using hVnonempty
    have hWnonempty' : ((Set.univ : Set Y) ∩ W).Nonempty := by
      simpa using hWnonempty
    have hpre' : ((Set.univ : Set Y) ∩ (V ∩ W)).Nonempty :=
      hpre V W hVopen hWopen hsub hVnonempty' hWnonempty'
    rcases hpre' with ⟨x, hx⟩
    have hxV : x ∈ V := by
      exact hx.2.1
    have hxW : x ∈ W := by
      exact hx.2.2
    exact (hdisj.notMem_of_mem_left hxV) hxW
  · intro hnot
    classical
    have hnot' :
        ∃ V W : Set Y, IsOpen V ∧ IsOpen W ∧ (Set.univ : Set Y) ⊆ V ∪ W ∧
          ((Set.univ : Set Y) ∩ V).Nonempty ∧ ((Set.univ : Set Y) ∩ W).Nonempty ∧
            ¬ ((Set.univ : Set Y) ∩ (V ∩ W)).Nonempty := by
      simpa [IsPreconnected] using hnot
    rcases hnot' with ⟨V, W, hVopen, hWopen, hsub, hVnonempty, hWnonempty, hinterempty⟩
    have hUnion : V ∪ W = (Set.univ : Set Y) := by
      exact Set.eq_univ_of_univ_subset hsub
    have hVnonempty' : V.Nonempty := by
      simpa using hVnonempty
    have hWnonempty' : W.Nonempty := by
      simpa using hWnonempty
    have hinterempty' : ¬ (V ∩ W).Nonempty := by
      simpa using hinterempty
    have hinter : V ∩ W = (∅ : Set Y) := by
      exact (Set.not_nonempty_iff_eq_empty).1 hinterempty'
    have hdisj : Disjoint V W := by
      exact (Set.disjoint_iff_inter_eq_empty).2 hinter
    refine ⟨V, W, hVopen, hWopen, hVnonempty', hWnonempty', hdisj, ?_⟩
    exact hUnion

/-- A point belongs to the connected component of another point exactly when a connected set
contains both points. -/
theorem mem_connectedComponent_iff_exists_isConnected
    {X : Type*} [TopologicalSpace X] {x y : X} :
    y ∈ connectedComponent x ↔ ∃ C : Set X, IsConnected C ∧ x ∈ C ∧ y ∈ C := by
  constructor
  · intro hy
    exact ⟨connectedComponent x, isConnected_connectedComponent, mem_connectedComponent, hy⟩
  · rintro ⟨C, hC, hxC, hyC⟩
    exact hC.subset_connectedComponent hxC hyC

end
