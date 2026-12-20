/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Leaf deletion in odd unicyclic graphs

A finite connected non-bipartite graph with equally many edges and vertices
either has degree two at every non-isolated vertex or has a leaf. Removing a
leaf preserves connectivity, equality of the edge and vertex counts, and
non-bipartiteness. These facts permit induction by deleting leaves until
the remaining graph is a cycle.
-/

public section

namespace SimpleGraph

/-- A connected non-bipartite graph with `|E| = |V|` is either a union
of cycles or it has a leaf. -/
lemma isCycles_or_exists_leaf_of_connected_card_eq {W : Type*}
    (H : SimpleGraph W) [Finite W] [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (hconn : H.Connected) (hcard : Nat.card H.edgeSet = Nat.card W)
    (hnon : ¬ H.IsBipartite) :
    H.IsCycles ∨ ∃ v : W, H.degree v = 1 := by
  classical
  by_cases hcyc : H.IsCycles
  · exact Or.inl hcyc
  · right
    have hnontriv : Nontrivial W := by
      by_contra hsub
      exact hnon (@IsTree.of_subsingleton W hconn.nonempty
        (not_nontrivial_iff_subsingleton.mp hsub) H).isBipartite
    have hdeg_pos : ∀ v : W, 0 < H.degree v := by
      intro v
      obtain ⟨w, hw⟩ := exists_ne v
      exact (hconn v w).degree_pos_left hw.symm
    by_cases hleaf : ∃ v : W, H.degree v = 1
    · exact hleaf
    · have hall_two : ∀ v : W, 2 ≤ H.degree v := by
        intro v
        have hpos : 1 ≤ H.degree v := Nat.succ_le_of_lt (hdeg_pos v)
        have hne_one : H.degree v ≠ 1 := by
          intro hv
          exact hleaf ⟨v, hv⟩
        omega
      have hgt_two : ∃ v : W, 2 < H.degree v := by
        by_contra hnot
        push Not at hnot
        apply hcyc
        intro v hv
        have hdeg_two : H.degree v = 2 := le_antisymm (hnot v) (hall_two v)
        rw [Set.ncard_eq_toFinset_card']
        simpa [hdeg_two] using (H.card_neighborSet_eq_degree (v := v))
      rcases hgt_two with ⟨v, hv⟩
      have hcard' : Fintype.card H.edgeSet = Fintype.card W := by
        simpa [Nat.card_eq_fintype_card] using hcard
      have hsum : ∑ w : W, H.degree w = 2 * Fintype.card W := by
        calc
          ∑ w : W, H.degree w = 2 * H.edgeFinset.card := by
            simpa using H.sum_degrees_eq_twice_card_edges
          _ = 2 * Fintype.card H.edgeSet := by rw [H.edgeFinset_card]
          _ = 2 * Fintype.card W := by rw [hcard']
      have hsum_lt : 2 * Fintype.card W < ∑ w : W, H.degree w := by
        calc
          2 * Fintype.card W = Fintype.card W * 2 := by ring
          _ = ∑ w : W, 2 := by simp
          _ < ∑ w : W, H.degree w := by
            exact Finset.sum_lt_sum (fun w _ ↦ hall_two w) ⟨v, Finset.mem_univ _, hv⟩
      omega

/-- Deleting a leaf from a connected graph with `|E| = |V|` preserves
connectedness and lowers both cardinalities by one. -/
lemma connected_card_eq_deleteLeaf {W : Type*} (H : SimpleGraph W)
    [Finite W] [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (hconn : H.Connected) (hcard : Nat.card H.edgeSet = Nat.card W) {v : W}
    (hleaf : H.degree v = 1) :
    let H' := H.induce ({v}ᶜ : Set W)
    H'.Connected ∧ Nat.card H'.edgeSet = Nat.card ↥({v}ᶜ : Set W) := by
  classical
  let H' := H.induce ({v}ᶜ : Set W)
  have hconn' : H'.Connected := hconn.induce_compl_singleton_of_degree_eq_one hleaf
  have hedge' : Nat.card H'.edgeSet = Nat.card H.edgeSet - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← H'.edgeFinset_card,
      H.card_edgeFinset_induce_compl_singleton, H.card_edgeFinset_deleteIncidenceSet, hleaf,
      H.edgeFinset_card]
  have hverts' : Nat.card ↥({v}ᶜ : Set W) = Nat.card W - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_compl_set]
    simp
  refine ⟨hconn', ?_⟩
  calc
    Nat.card H'.edgeSet = Nat.card H.edgeSet - 1 := hedge'
    _ = Nat.card W - 1 := by rw [hcard]
    _ = Nat.card ↥({v}ᶜ : Set W) := hverts'.symm

/-- Deleting a leaf from a non-bipartite graph cannot create a
bipartition, because any bipartite coloring of the complement extends by coloring the leaf
opposite to its unique neighbor. -/
lemma induceComplSingleton_not_isBipartite_of_leaf {W : Type*} (H : SimpleGraph W)
    [Finite W] [Fintype W] [DecidableEq W] [DecidableRel H.Adj] {v : W}
    (hleaf : H.degree v = 1) (hnon : ¬ H.IsBipartite) :
    ¬ (H.induce ({v}ᶜ : Set W)).IsBipartite := by
  classical
  intro hbip
  let H' : SimpleGraph ↥({v}ᶜ : Set W) := H.induce ({v}ᶜ : Set W)
  obtain ⟨u, huv, hu_unique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hleaf
  have hu' : u ∈ ({v}ᶜ : Set W) := by
    simpa [Set.mem_compl_iff] using huv.ne.symm
  have huv_ne : u ≠ v := by
    simpa [Set.mem_compl_iff] using hu'
  let c : H'.Coloring Bool := hbip.toColoring (by decide)
  let color : W → Bool :=
    fun x ↦
      if hx : x = v then
        !(c ⟨u, hu'⟩)
      else
        c ⟨x, by simpa [Set.mem_compl_iff] using hx⟩
  have hcolor_v : color v = !(c ⟨u, hu'⟩) := by
    simp [color]
  have hcolor_u : color u = c ⟨u, hu'⟩ := by
    simp [color, huv_ne]
  let d : H.Coloring Bool :=
    SimpleGraph.Coloring.mk
      color
      (by
        intro x y hxy
        -- Check the three adjacency patterns: the leaf edge from either side, or an edge inside
        -- the deleted graph where the original bipartite coloring already works.
        by_cases hx : x = v
        · have hyu : y = u := hu_unique y (hx ▸ hxy)
          subst hx
          subst hyu
          rw [hcolor_v, hcolor_u]
          simp
        · by_cases hy : y = v
          · have hxu : x = u := hu_unique x (hy ▸ hxy.symm)
            subst hy
            subst hxu
            rw [hcolor_u, hcolor_v]
            simp
          · have hxy' :
              H'.Adj ⟨x, by simpa [Set.mem_compl_iff] using hx⟩
                ⟨y, by simpa [Set.mem_compl_iff] using hy⟩ := by
              simpa [H', SimpleGraph.induce_adj]
            simpa [color, hx, hy] using c.valid hxy')
  exact hnon d.colorable

end SimpleGraph
