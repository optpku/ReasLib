/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import ReasLib.Combinatorics.Quiver.Path
public import ReasLib.Combinatorics.SimpleGraph.Matching

/-!
# Auxiliary digraphs for bipartite matchings

The auxiliary digraph orients unmatched edges from the first side of the
bipartition to the second, and matched edges in the reverse direction. In
a bipartite graph, a path from an unmatched vertex on the first side to
an unmatched vertex on the second is augmenting exactly when it follows
these orientations.

For a minimum-weight matching of fixed cardinality, an auxiliary circuit
has nonnegative length whenever exchanging along it produces a matching
of the same size whose weight changes by the circuit length.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.4.
-/

public section

universe u

namespace SimpleGraph

variable {V : Type u} (G : SimpleGraph V)

/-- The auxiliary digraph obtained by orienting unmatched edges from `U` to `W` and matched edges
from `W` to `U`. -/
@[expose] def matchingAuxiliaryDigraph (U W : Set V) (M : G.Subgraph) : Digraph V where
  Adj x y :=
    (x ∈ U ∧ y ∈ W ∧ G.Adj x y ∧ ¬ M.Adj x y) ∨
      x ∈ W ∧ y ∈ U ∧ M.Adj x y

/-- An auxiliary arc goes from `U` to `W` along an edge outside `M`, or from `W` to `U`
along an edge of `M`. -/
theorem matchingAuxiliaryDigraph_adj_iff (U W : Set V) (M : G.Subgraph) {x y : V} :
    (matchingAuxiliaryDigraph G U W M).Adj x y ↔
      (x ∈ U ∧ y ∈ W ∧ G.Adj x y ∧ ¬ M.Adj x y) ∨
        x ∈ W ∧ y ∈ U ∧ M.Adj x y :=
  Iff.rfl

/-- If `M` is a minimum-weight matching of cardinality `k` and every circuit in its auxiliary
digraph yields a matching of cardinality `k` whose weight is the weight of `M` plus the additive
length of the circuit, then the auxiliary digraph has no negative-length circuit. -/
theorem hasNoNegativeLengthCircuit_matchingAuxiliaryDigraph
    {α : Type*} [AddCommMonoid α] [Preorder α] [IsOrderedCancelAddMonoid α]
    {V : Type u} [Finite V] (G : SimpleGraph V)
    (w : Sym2 V → α)
    (k : ℕ)
    (U W : Set V)
    (M : G.Subgraph)
    (hM_min : Subgraph.IsMinimumWeightMatchingOfCardinality w k M)
    (ℓ : ∀ {x y : V}, (matchingAuxiliaryDigraph G U W M).Edge x y → α)
    (h_circuit_exchange :
      ∀ ⦃u : V⦄ (C : (matchingAuxiliaryDigraph G U W M).Path u u),
        C.IsCircuit →
        ∃ N : G.Subgraph,
          N.IsMatching ∧
            N.edgeSet.ncard = k ∧
              Subgraph.matchingWeight w N = Subgraph.matchingWeight w M + C.addWeight ℓ) :
    (matchingAuxiliaryDigraph G U W M).HasNoNegativeLengthCircuit ℓ := by
  apply (Digraph.hasNoNegativeLengthCircuit_iff (matchingAuxiliaryDigraph G U W M) ℓ).2
  intro u C hC
  -- Compare `M` to the same-cardinality matching produced by exchanging along the circuit `C`.
  obtain ⟨N, hN_matching, hN_card, hN_weight⟩ := h_circuit_exchange C hC
  have h_weight_le : Subgraph.matchingWeight w M ≤ Subgraph.matchingWeight w N :=
    hM_min.minimum N hN_matching hN_card
  -- Substitute the circuit exchange weight and cancel the common matching weight.
  exact nonneg_of_le_add_right (h_weight_le.trans_eq hN_weight)

namespace Walk

/-- A walk is a directed `U \ M.support`-to-`W \ M.support` path in the auxiliary digraph when it
is simple and each consecutive edge follows the auxiliary orientation. -/
@[expose] def IsMatchingAuxiliaryDigraphPath
    (U W : Set V) (M : G.Subgraph) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧
    u ∈ U \ M.support ∧
    v ∈ W \ M.support ∧
    ∀ i, i < p.length →
      (matchingAuxiliaryDigraph G U W M).Adj (p.getVert i) (p.getVert (i + 1))

/-- The auxiliary-digraph path predicate records simplicity, uncovered endpoints on the specified
sides, and an auxiliary arc for each successive pair of vertices. -/
theorem isMatchingAuxiliaryDigraphPath_iff
    (U W : Set V) (M : G.Subgraph) {u v : V} (p : G.Walk u v) :
    IsMatchingAuxiliaryDigraphPath G U W M p ↔
      p.IsPath ∧
        u ∈ U \ M.support ∧
        v ∈ W \ M.support ∧
        ∀ i, i < p.length →
          (matchingAuxiliaryDigraph G U W M).Adj (p.getVert i) (p.getVert (i + 1)) :=
  Iff.rfl

/-- In a bipartite graph, endpoints on opposite sides cannot be joined by the nil walk. -/
private lemma notNil_of_mem_bipartition
    {U W : Set V} {u v : V} (p : G.Walk u v) (hUW : G.IsBipartiteWith U W)
    (hu : u ∈ U) (hv : v ∈ W) :
    ¬ p.Nil := by
  exact Walk.not_nil_of_ne (fun huv => Set.disjoint_left.mp hUW.disjoint hu (huv ▸ hv))

/-- The first edge of an augmenting path starting in `U` is an auxiliary arc for the bipartition
`U, W`. -/
private lemma firstAuxiliaryArc_of_isMatchingAugmenting
    {U W : Set V} {M : G.Subgraph} {u v : V} {p : G.Walk u v}
    (hUW : G.IsBipartiteWith U W) (hp : IsMatchingAugmenting M p)
    (hu : u ∈ U) :
    (matchingAuxiliaryDigraph G U W M).Adj u p.snd := by
  have hu_uncovered := hp.start_uncovered
  have hpn := hp.not_nil
  have husnd : G.Adj u p.snd := p.adj_snd hpn
  have hsndW : p.snd ∈ W := hUW.mem_of_mem_adj hu husnd
  have hnotM : ¬ M.Adj u p.snd := by
    intro husndM
    exact hu_uncovered (M.mem_support.2 ⟨p.snd, husndM⟩)
  exact Or.inl ⟨hu, hsndW, husnd, hnotM⟩

/-- At an internal vertex of an alternating path, consecutive path edges have opposite
matching status. -/
private lemma matchingStatus_switches_of_isAlternating {u v : V} {M : G.Subgraph} {p : G.Walk u v}
    (hp : p.IsPath) (halt : (p.toSubgraph.spanningCoe).IsAlternating M.spanningCoe)
    {i : ℕ} (hi : i + 1 < p.length) :
    M.Adj (p.getVert i) (p.getVert (i + 1)) ↔
      ¬ M.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) := by
  have hne : p.getVert i ≠ p.getVert (i + 2) := by
    intro hEq
    apply hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; lia)
      (by simp only [Set.mem_ofPred_eq]; lia) at hEq
    lia
  have hprev : p.toSubgraph.Adj (p.getVert (i + 1)) (p.getVert i) := by
    simpa using (p.toSubgraph_adj_getVert (by lia : i < p.length)).symm
  have hnext : p.toSubgraph.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) := by
    simpa using p.toSubgraph_adj_getVert hi
  have hAlt :
      M.Adj (p.getVert (i + 1)) (p.getVert i) ↔
        ¬ M.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) := by
    simpa [SimpleGraph.Subgraph.spanningCoe] using halt hne hprev hnext
  constructor
  · intro him
    exact hAlt.mp him.symm
  · intro hiNext
    by_contra him
    have hnotPrev : ¬ M.Adj (p.getVert (i + 1)) (p.getVert i) := by
      intro h
      exact him h.symm
    exact hnotPrev (hAlt.mpr hiNext)

/-- Every edge of an augmenting path starting in `U` follows the auxiliary orientation for
the bipartition `U, W`. -/
lemma auxiliaryDigraph_adj_of_isMatchingAugmenting
    {U W : Set V} {M : G.Subgraph} {u v : V} {p : G.Walk u v}
    (hUW : G.IsBipartiteWith U W) (hp : IsMatchingAugmenting M p)
    (hu : u ∈ U) :
    ∀ i, i < p.length →
      (matchingAuxiliaryDigraph G U W M).Adj (p.getVert i) (p.getVert (i + 1)) := by
  have hp_alt : IsMatchingAlternating M p := hp.toIsMatchingAlternating
  have hp_alt' := isMatchingAlternating_iff.mp hp_alt
  rcases hp_alt' with ⟨hp_path, hp_alt⟩
  intro i hi
  induction i with
  | zero =>
      simpa [SimpleGraph.Walk.getVert_zero] using
        firstAuxiliaryArc_of_isMatchingAugmenting G hUW hp hu
  | succ i ih =>
      have hcur : (matchingAuxiliaryDigraph G U W M).Adj (p.getVert i) (p.getVert (i + 1)) :=
        ih (by lia)
      have hnextG : G.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) := by
        exact (p.toSubgraph_adj_getVert hi).adj_sub
      have hswitch := matchingStatus_switches_of_isAlternating G hp_path hp_alt hi
      rcases hcur with hcur | hcur
      · have hnextMatched : M.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) := by
          by_contra hnot
          exact hcur.2.2.2 (hswitch.mpr hnot)
        exact Or.inr ⟨hcur.2.1, hUW.mem_of_mem_adj' hcur.2.1 hnextG.symm, hnextMatched⟩
      · have hnextUnmatched : ¬ M.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) :=
          hswitch.mp hcur.2.2
        exact Or.inl ⟨hcur.2.1, hUW.mem_of_mem_adj hcur.2.1 hnextG, hnextG, hnextUnmatched⟩

/-- At an internal vertex, two consecutive auxiliary arcs have opposite matching status
when `U, W` is a bipartition. -/
private lemma matchingStatus_iff_not_next_of_auxiliaryArcs
    {U W : Set V} {M : G.Subgraph} {u v : V} {p : G.Walk u v}
    (hUW : G.IsBipartiteWith U W)
    (haux : ∀ i, i < p.length →
      (matchingAuxiliaryDigraph G U W M).Adj (p.getVert i) (p.getVert (i + 1)))
    {i : ℕ} (hi0 : 0 < i) (hil : i < p.length) :
    M.Adj (p.getVert i) (p.getVert (i - 1)) ↔
      ¬ M.Adj (p.getVert i) (p.getVert (i + 1)) := by
  have hprev :
      (matchingAuxiliaryDigraph G U W M).Adj (p.getVert (i - 1)) (p.getVert i) := by
    have hpred : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.succ_le_iff.mp hi0)
    simpa [hpred] using haux (i - 1) (by lia)
  have hnext := haux i hil
  rcases hprev with hprev | hprev
  · have hnotU : p.getVert i ∉ U := Set.disjoint_right.mp hUW.disjoint hprev.2.1
    have hnextMatched : M.Adj (p.getVert i) (p.getVert (i + 1)) := by
      rcases hnext with hnext | hnext
      · exact (hnotU hnext.1).elim
      · exact hnext.2.2
    constructor
    · intro him1 _
      exact hprev.2.2.2 him1.symm
    · intro hiNext
      exact (hiNext hnextMatched).elim
  · have hnotW : p.getVert i ∉ W := Set.disjoint_left.mp hUW.disjoint hprev.2.1
    have hnextUnmatched : ¬ M.Adj (p.getVert i) (p.getVert (i + 1)) := by
      rcases hnext with hnext | hnext
      · exact hnext.2.2.2
      · exact (hnotW hnext.1).elim
    constructor
    · intro _
      exact hnextUnmatched
    · intro _
      exact hprev.2.2.symm

/-- A vertex with two distinct neighbors in the subgraph of a nonempty path occurs at an
internal index of that path. -/
private lemma existsInternalIndex_of_two_path_neighbors
    {u v x y z : V} {p : G.Walk u v} (hp : p.IsPath) (hpn : ¬ p.Nil)
    (hxy : p.toSubgraph.Adj x y) (hxz : p.toSubgraph.Adj x z) (hyz : y ≠ z) :
    ∃ i, 0 < i ∧ i < p.length ∧ x = p.getVert i := by
  have hx_support : x ∈ p.support := p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hxy)
  have hx_ne_start : x ≠ u := by
    intro hxu
    have hy_mem : y ∈ p.toSubgraph.neighborSet u := by
      exact (p.toSubgraph.mem_neighborSet _ _).2 <| by simpa [hxu] using hxy
    have hz_mem : z ∈ p.toSubgraph.neighborSet u := by
      exact (p.toSubgraph.mem_neighborSet _ _).2 <| by simpa [hxu] using hxz
    rw [hp.neighborSet_toSubgraph_startpoint hpn] at hy_mem hz_mem
    exact hyz (hy_mem.trans hz_mem.symm)
  have hx_ne_end : x ≠ v := by
    intro hxv
    have hy_mem : y ∈ p.toSubgraph.neighborSet v := by
      exact (p.toSubgraph.mem_neighborSet _ _).2 <| by simpa [hxv] using hxy
    have hz_mem : z ∈ p.toSubgraph.neighborSet v := by
      exact (p.toSubgraph.mem_neighborSet _ _).2 <| by simpa [hxv] using hxz
    rw [hp.neighborSet_toSubgraph_endpoint hpn] at hy_mem hz_mem
    exact hyz (hy_mem.trans hz_mem.symm)
  exact existsInternalIndex_of_mem_support_ne_endpoints hp hx_support hx_ne_start hx_ne_end

/-- A path in a bipartite graph with endpoints on the two sides is `M`-augmenting exactly when the
same ordered walk is a directed path in the auxiliary digraph associated with `M`. -/
theorem isMatchingAugmenting_iff_auxiliaryDigraphPath
    {U W : Set V} {M : G.Subgraph} (hUW : G.IsBipartiteWith U W) {u v : V} (p : G.Walk u v) :
    (IsMatchingAugmenting M p ∧ u ∈ U ∧ v ∈ W) ↔
      IsMatchingAuxiliaryDigraphPath G U W M p := by
  constructor
  · rintro ⟨hp, hu, hv⟩
    have hp' := isMatchingAugmenting_iff.mp hp
    rcases hp' with ⟨hp_alt, _, hu_uncovered, hv_uncovered⟩
    have hp_alt' := isMatchingAlternating_iff.mp hp_alt
    rcases hp_alt' with ⟨hp_path, hp_alt⟩
    refine ⟨hp_path, ⟨hu, hu_uncovered⟩, ⟨hv, hv_uncovered⟩, ?_⟩
    exact auxiliaryDigraph_adj_of_isMatchingAugmenting G hUW hp hu
  · intro hp
    have hp' :
        p.IsPath ∧
          u ∈ U \ M.support ∧
          v ∈ W \ M.support ∧
          ∀ i, i < p.length →
            (matchingAuxiliaryDigraph G U W M).Adj (p.getVert i) (p.getVert (i + 1)) := by
      simpa [IsMatchingAuxiliaryDigraphPath] using hp
    rcases hp' with ⟨hp_path, hu, hv, haux⟩
    have hpn := notNil_of_mem_bipartition G p hUW hu.1 hv.1
    have hp_alt : (p.toSubgraph.spanningCoe).IsAlternating M.spanningCoe := by
      intro x y z hyz hxy hxz
      have hxy' : p.toSubgraph.Adj x y := by
        simpa [SimpleGraph.Subgraph.spanningCoe] using hxy
      have hxz' : p.toSubgraph.Adj x z := by
        simpa [SimpleGraph.Subgraph.spanningCoe] using hxz
      change M.Adj x y ↔ ¬ M.Adj x z
      obtain ⟨i, hi0, hil, hxi⟩ :=
        existsInternalIndex_of_two_path_neighbors G hp_path hpn hxy' hxz' hyz
      have hy_mem : y ∈ p.toSubgraph.neighborSet (p.getVert i) := by
        exact (p.toSubgraph.mem_neighborSet _ _).2 <| by simpa [hxi] using hxy'
      have hz_mem : z ∈ p.toSubgraph.neighborSet (p.getVert i) := by
        exact (p.toSubgraph.mem_neighborSet _ _).2 <| by simpa [hxi] using hxz'
      rw [hp_path.neighborSet_toSubgraph_internal (by lia) hil] at hy_mem hz_mem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem hz_mem
      rcases hy_mem with rfl | rfl
      · rcases hz_mem with rfl | rfl
        · exact (hyz rfl).elim
        · simpa [hxi] using
            matchingStatus_iff_not_next_of_auxiliaryArcs G hUW haux hi0 hil
      · rcases hz_mem with rfl | rfl
        · have hlocal :=
            matchingStatus_iff_not_next_of_auxiliaryArcs G hUW haux hi0 hil
          constructor
          · intro hyMatched hzMatched
            have hnot : ¬ M.Adj (p.getVert i) (p.getVert (i + 1)) := by
              exact hlocal.mp (by simpa [hxi] using hzMatched)
            exact hnot (by simpa [hxi] using hyMatched)
          · intro hyNotMatched
            by_contra hzNotMatched
            have hprevMatched : M.Adj (p.getVert i) (p.getVert (i - 1)) := by
              exact hlocal.mpr (by simpa [hxi] using hzNotMatched)
            exact hyNotMatched (by simpa [hxi] using hprevMatched)
        · exact (hyz rfl).elim
    have hp_alt_class : IsMatchingAlternating M p :=
      isMatchingAlternating_iff.mpr ⟨hp_path, hp_alt⟩
    have hp_aug : IsMatchingAugmenting M p :=
      isMatchingAugmenting_iff.mpr ⟨hp_alt_class, hpn, hu.2, hv.2⟩
    exact ⟨hp_aug, hu.1, hv.1⟩

end Walk

/-- In a bipartite graph, there exists an `M`-augmenting path with
endpoints on `U` and `W` if and only if there exists a directed path in the auxiliary digraph from
an uncovered vertex of `U` to an uncovered vertex of `W`. -/
theorem exists_matchingAugmenting_iff_exists_auxiliaryDigraphPath
    {U W : Set V} {M : G.Subgraph} (hUW : G.IsBipartiteWith U W) :
    (∃ (u v : V) (p : G.Walk u v), Walk.IsMatchingAugmenting M p ∧ u ∈ U ∧ v ∈ W) ↔
      ∃ (u v : V) (p : G.Walk u v), Walk.IsMatchingAuxiliaryDigraphPath G U W M p := by
  constructor
  · rintro ⟨u, v, p, hp, hu, hv⟩
    exact ⟨u, v, p, (Walk.isMatchingAugmenting_iff_auxiliaryDigraphPath
      G hUW p).mp ⟨hp, hu, hv⟩⟩
  · rintro ⟨u, v, p, hp⟩
    exact ⟨u, v, p, (Walk.isMatchingAugmenting_iff_auxiliaryDigraphPath
      G hUW p).mpr hp⟩

end SimpleGraph
