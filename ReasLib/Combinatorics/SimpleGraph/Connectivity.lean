/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Connected components and spanning paths

When one vertex set in a finite graph is larger than another, some connected
component meets the first set in more vertices than it meets the second.

In a finite graph of maximum degree at most two, the two path neighbors of an
internal vertex exhaust its neighbors in the graph. A vertex of degree one
starts a path spanning its connected component, and the other endpoint has
only its predecessor as a neighbor.
-/

public section

open scoped BigOperators

namespace SimpleGraph

variable {V : Type*}

private theorem exists_connectedComponent_ncard_inter_lt_of_fintype [Finite V]
    (H : SimpleGraph V) [Fintype H.ConnectedComponent] {A B : Set V}
    (hBA : B.ncard < A.ncard) :
    ∃ c : H.ConnectedComponent, (B ∩ c.supp).ncard < (A ∩ c.supp).ncard := by
  classical
  have hpair (S : Set V) :
      Pairwise fun c d : H.ConnectedComponent ↦ Disjoint (S ∩ c.supp) (S ∩ d.supp) := by
    intro c d hcd
    exact (H.pairwise_disjoint_supp_connectedComponent hcd).mono
      Set.inter_subset_right Set.inter_subset_right
  have hunion (S : Set V) : ⋃ c : H.ConnectedComponent, S ∩ c.supp = S := by
    -- Intersecting the component partition with `S` partitions `S` itself.
    rw [← Set.inter_iUnion, H.iUnion_connectedComponentSupp, Set.inter_univ]
  have hncard (S : Set V) : S.ncard = ∑ c : H.ConnectedComponent, (S ∩ c.supp).ncard := by
    -- Pairwise disjointness turns the component partition into an exact cardinality sum.
    rw [← finsum_eq_sum_of_fintype, ← Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _)
      (hpair S), hunion]
  rw [hncard B, hncard A] at hBA
  obtain ⟨c, -, hc⟩ := Finset.exists_lt_of_sum_lt hBA
  exact ⟨c, hc⟩

/-- If one vertex set in a finite graph is larger than another, its intersection with the
support of some connected component is also larger. -/
theorem exists_connectedComponent_ncard_inter_lt [Finite V] (H : SimpleGraph V) {A B : Set V}
    (hBA : B.ncard < A.ncard) :
    ∃ c : H.ConnectedComponent, (B ∩ c.supp).ncard < (A ∩ c.supp).ncard :=
  @exists_connectedComponent_ncard_inter_lt_of_fintype V _ H (Fintype.ofFinite _) A B hBA

/-- At a vertex of a path distinct from both endpoints, an ambient degree bound of two
forces the ambient and path-subgraph neighbor sets to coincide. -/
lemma Walk.IsPath.neighborSet_eq_toSubgraph_of_internal [Finite V] {H : SimpleGraph V}
    (hdeg : ∀ x : V, (H.neighborSet x).ncard ≤ 2) {u v x : V} {p : H.Walk u v}
    (hp : p.IsPath) (hx : x ∈ p.support) (hxu : x ≠ u) (hxv : x ≠ v) :
    H.neighborSet x = p.toSubgraph.neighborSet x := by
  obtain ⟨i, hxi, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have hi0 : 0 < i := Nat.pos_iff_ne_zero.mpr (fun hzero ↦ hxu (by simpa [hzero] using hxi.symm))
  have hil : i < p.length := lt_of_le_of_ne hi
    (fun hlength ↦ hxv (by simpa [hlength] using hxi.symm))
  have hpathCard : (p.toSubgraph.neighborSet x).ncard = 2 := by
    rw [← hxi, hp.ncard_neighborSet_toSubgraph_internal_eq_two (by omega) hil]
  -- The two path neighbors already exhaust the ambient degree bound.
  exact (Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
    (by simpa [hpathCard] using hdeg x)).symm

/-- In a finite graph of maximum degree at most two, a vertex `u` with a singleton neighborhood
starts a nonempty path spanning its connected component. At the far endpoint, the only
neighbor is the penultimate vertex of the path. -/
lemma exists_spanning_path_of_neighborSet_eq_singleton [Finite V] {H : SimpleGraph V}
    (hdeg : ∀ x : V, (H.neighborSet x).ncard ≤ 2) {u w : V}
    (huw : H.neighborSet u = {w}) :
    ∃ (v : V) (p : H.Walk u v), p.IsPath ∧ ¬ p.Nil ∧
      p.toSubgraph.verts = (H.connectedComponentMk u).supp ∧
      H.neighborSet v = {p.penultimate} := by
  classical
  let lengths : Set ℕ :=
    {n | ∃ (v : V) (p : H.Walk u v), p.IsPath ∧ p.length = n}
  let edgeFintype : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  have hlengthsFinite : lengths.Finite :=
    Set.Finite.subset (Set.finite_le_nat (@SimpleGraph.edgeFinset V H edgeFintype).card)
      fun n ⟨v, p, hp, hn⟩ ↦ by
        rw [← hn]
        exact @Walk.IsTrail.length_le_card_edgeFinset V H edgeFintype u v p hp.isTrail
  obtain ⟨maxLength, ⟨⟨v, p, hp, hpLength⟩, hmax⟩⟩ :=
    hlengthsFinite.exists_maximal ⟨0, u, .nil, by simp⟩
  have hmaxPath {v' : V} (p' : H.Walk u v') (hp' : p'.IsPath) :
      p'.length ≤ p.length := by
    rw [hpLength]
    by_contra hle
    have hlt : maxLength < p'.length := Nat.lt_of_not_ge hle
    exact (Nat.not_le_of_gt hlt) (hmax ⟨v', p', hp', rfl⟩ hlt.le)
  have huwAdj : H.Adj u w := by
    have : w ∈ H.neighborSet u := by rw [huw]; simp
    exact this
  have hpNotNil : ¬ p.Nil := by
    intro hpNil
    have hshort := hmaxPath huwAdj.toWalk (Walk.IsPath.of_adj huwAdj)
    have hone : 1 ≤ p.length := by simpa using hshort
    have hpLengthZero : p.length = 0 := hpNil.length_eq_zero
    omega
  have hpSnd : p.snd = w := by
    have hsnd : p.snd ∈ H.neighborSet u := p.adj_snd hpNotNil
    rw [huw] at hsnd
    simpa using hsnd
  have hclosed : ∀ x ∈ p.support, ∀ y, H.Adj x y → y ∈ p.support := by
    intro x hx y hxy
    by_cases hxu : x = u
    · subst x
      have hy : y ∈ H.neighborSet u := hxy
      rw [huw] at hy
      have hyw : y = w := by simpa using hy
      rw [hyw, ← hpSnd]
      exact p.getVert_mem_support 1
    by_cases hxv : x = v
    · subst x
      by_contra hy
      have hlong := hmaxPath (p.concat hxy) (hp.concat hy hxy)
      rw [p.length_concat] at hlong
      omega
    · have hneighbors := hp.neighborSet_eq_toSubgraph_of_internal hdeg hx hxu hxv
      have hyPath : y ∈ p.toSubgraph.neighborSet x := by
        rw [← hneighbors]
        exact hxy
      exact p.mem_verts_toSubgraph.mp (p.toSubgraph.neighborSet_subset_verts x hyPath)
  have hverts : p.toSubgraph.verts = (H.connectedComponentMk u).supp := by
    ext x
    constructor
    · intro hx
      have hxSupport : x ∈ p.support := p.mem_verts_toSubgraph.mp hx
      have hreach : H.Reachable u x := (p.takeUntil x hxSupport).reachable
      exact ConnectedComponent.sound hreach |>.symm
    · intro hx
      have hreach : H.Reachable u x :=
        (H.connectedComponentMk u).reachable_of_mem_supp
          ConnectedComponent.connectedComponentMk_mem hx
      let P : H.Subgraph := (⊤ : H.Subgraph).induce {x | x ∈ p.support}
      have huP : u ∈ P.verts := by simp [P, p.start_mem_support]
      have hclosure : ∀ z ∈ P.verts, ∀ y, H.Adj z y → P.Adj z y := by
        intro z hz y hzy
        have hzSupport : z ∈ p.support := by simpa [P] using hz
        exact ⟨hzSupport, hclosed z hzSupport y hzy, hzy⟩
      have hxP : x ∈ P.verts := hreach.mem_subgraphVerts hclosure huP
      exact p.mem_verts_toSubgraph.mpr (by simpa [P] using hxP)
  have hendNeighbors : H.neighborSet v = {p.penultimate} := by
    ext x
    constructor
    · intro hx
      have hxAdj : H.Adj v x := hx
      have hxSupport : x ∈ p.support := hclosed v p.end_mem_support x hxAdj
      by_cases hxu : x = u
      · subst x
        have hvSnd : v = p.snd := by
          have hv : v ∈ H.neighborSet u := hxAdj.symm
          rw [huw] at hv
          have hvw : v = w := by simpa using hv
          exact hvw.trans hpSnd.symm
        have hvPath : p.toSubgraph.Adj v u := by
          simpa only [hvSnd] using (p.toSubgraph_adj_snd hpNotNil).symm
        have hvPathReverse : p.reverse.toSubgraph.Adj v u := by
          rw [Walk.toSubgraph_reverse]
          exact hvPath
        have hpen : p.penultimate = u := by
          simpa [Walk.snd_reverse] using hp.reverse.snd_of_toSubgraph_adj hvPathReverse
        simp [hpen]
      · have hxv : x ≠ v := by
          intro hxv
          subst x
          exact H.loopless.irrefl v hxAdj
        have hneighbors :=
          hp.neighborSet_eq_toSubgraph_of_internal hdeg hxSupport hxu hxv
        have hxPath : p.toSubgraph.Adj v x := by
          have : v ∈ H.neighborSet x := hxAdj.symm
          rw [hneighbors] at this
          exact this.symm
        have hxPathReverse : p.reverse.toSubgraph.Adj v x := by
          rw [Walk.toSubgraph_reverse]
          exact hxPath
        have hpen : p.penultimate = x := by
          simpa [Walk.snd_reverse] using hp.reverse.snd_of_toSubgraph_adj hxPathReverse
        simp [hpen]
    · intro hx
      have hpen : x = p.penultimate := by simpa using hx
      subst x
      exact (p.toSubgraph_adj_penultimate hpNotNil).symm.adj_sub
  exact ⟨v, p, hp, hpNotNil, hverts, hendNeighbors⟩

end SimpleGraph
