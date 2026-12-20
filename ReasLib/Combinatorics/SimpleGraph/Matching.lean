/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Set.Finite.Lemmas
import ReasLib.Combinatorics.SimpleGraph.Connectivity

/-!
# Weighted matchings and augmenting paths

This module defines minimum-weight matchings of prescribed cardinality and
minimum-weight perfect matchings. It gives a sufficient condition for a
shortest augmenting path to extend a minimum-weight matching by one edge.
For bipartite graphs it relates the matched vertices on either side to the
matching's edge set, yielding cardinality criteria for perfect matchings.

Toggling the edges along an augmenting path produces a matching with one more
edge. In the other direction, the symmetric difference with a larger matching
yields an augmenting path. Thus a matching in a finite graph has maximum
cardinality exactly when it has no augmenting path.
-/

public section

open scoped BigOperators symmDiff

namespace SimpleGraph
namespace Subgraph

variable {V α : Type*} {G : SimpleGraph V}

section Weights

variable [Finite V] [AddCommMonoid α]
/-- The total weight of a subgraph, computed by summing the weights of its edges. -/
noncomputable def matchingWeight (w : Sym2 V → α) (M : G.Subgraph) : α :=
  -- Local instance justification (noncanonical choice): the finite edge subtype has no canonical Fintype.
  letI : Fintype M.edgeSet := Fintype.ofFinite M.edgeSet
  ∑ e : M.edgeSet, w e

/-- Expands `matchingWeight` as the sum of the edge weights over the edge set of the subgraph. -/
theorem matchingWeight_eq_sum (w : Sym2 V → α) (M : G.Subgraph) :
    matchingWeight w M =
      -- Local instance justification (noncanonical choice): the theorem unfolds the finite edge sum.
      letI : Fintype M.edgeSet := Fintype.ofFinite M.edgeSet
      ∑ e : M.edgeSet, w e := by
  -- Local instance justification (noncanonical choice): expose the same finite edge subtype sum.
  letI : Fintype M.edgeSet := Fintype.ofFinite M.edgeSet
  rfl

variable [Preorder α]

/-- A matching has minimum weight among the matchings of cardinality `k` when it has cardinality
`k` and no competing matching of cardinality `k` has smaller total weight. -/
@[mk_iff]
structure IsMinimumWeightMatchingOfCardinality
    (w : Sym2 V → α) (k : ℕ) (M : G.Subgraph) : Prop where
  isMatching : M.IsMatching
  card : M.edgeSet.ncard = k
  minimum : ∀ M' : G.Subgraph,
    M'.IsMatching →
    M'.edgeSet.ncard = k →
    matchingWeight w M ≤ matchingWeight w M'

/-- Constructs a minimum-weight matching of a prescribed cardinality from its defining fields. -/
def IsMinimumWeightMatchingOfCardinality.of
    (w : Sym2 V → α) (k : ℕ) (M : G.Subgraph)
    (isMatching : M.IsMatching)
    (card : M.edgeSet.ncard = k)
    (minimum : ∀ M' : G.Subgraph,
      M'.IsMatching →
      M'.edgeSet.ncard = k →
      matchingWeight w M ≤ matchingWeight w M') :
    IsMinimumWeightMatchingOfCardinality w k M :=
  ⟨isMatching, card, minimum⟩

/-- A perfect matching is minimum-weight when its total weight is at most that of every other perfect matching. -/
@[mk_iff]
structure IsMinimumWeightPerfectMatching
    (w : Sym2 V → α) (M : G.Subgraph) : Prop where
  isPerfectMatching : M.IsPerfectMatching
  minimum : ∀ M' : G.Subgraph,
    M'.IsPerfectMatching →
    matchingWeight w M ≤ matchingWeight w M'

/-- Constructs a minimum-weight perfect matching from its perfectness and minimum-weight fields. -/
def IsMinimumWeightPerfectMatching.of
    (w : Sym2 V → α) (M : G.Subgraph)
    (isPerfectMatching : M.IsPerfectMatching)
    (minimum : ∀ M' : G.Subgraph,
      M'.IsPerfectMatching →
      matchingWeight w M ≤ matchingWeight w M') :
    IsMinimumWeightPerfectMatching w M :=
  ⟨isPerfectMatching, minimum⟩

/-- The minimum-weight perfect-matching predicate is equivalent to its defining conjunction of fields. -/
theorem isBipartiteWith_and_isMinimumWeightPerfectMatching_iff
    {U W : Set V} (w : Sym2 V → α) (M : G.Subgraph) :
    G.IsBipartiteWith U W ∧ IsMinimumWeightPerfectMatching w M ↔
      G.IsBipartiteWith U W ∧
        M.IsPerfectMatching ∧
          ∀ M' : G.Subgraph, M'.IsPerfectMatching → matchingWeight w M ≤ matchingWeight w M' :=
  by rw [isMinimumWeightPerfectMatching_iff]

end Weights

end Subgraph

namespace Subgraph.IsMatching

variable {V : Type*} {G : SimpleGraph V}

/-- Enumerating the vertices of a matching counts each edge twice. -/
private lemma ncard_verts_eq_two_mul_ncard_edgeSet_of_fintype [Fintype V] {K : G.Subgraph}
    (hK : K.IsMatching) :
    K.verts.ncard = 2 * K.edgeSet.ncard := by
  classical
  -- On a matching, covered vertices have degree `1` and uncovered vertices have degree `0`.
  have hdeg : ∀ x : V, K.spanningCoe.degree x = if x ∈ K.verts then 1 else 0 := by
    intro x
    by_cases hx : x ∈ K.verts
    · have hdegK : K.degree x = 1 :=
        (SimpleGraph.Subgraph.isMatching_iff_forall_degree (M := K)).mp hK x hx
      simp [hx, Subgraph.degree_spanningCoe, hdegK]
    · have hdegK : K.degree x = 0 := K.degree_of_notMem_verts hx
      simp [hx, Subgraph.degree_spanningCoe, hdegK]
  have hsum : Fintype.card K.verts = 2 * Fintype.card K.spanningCoe.edgeSet := by
    -- Summing degrees counts covered vertices, and the handshaking lemma counts edges.
    calc
      Fintype.card K.verts = ∑ x : V, K.spanningCoe.degree x := by
        rw [Fintype.card_subtype]
        rw [Finset.card_eq_sum_ones]
        simp [hdeg]
      _ = 2 * K.spanningCoe.edgeFinset.card := K.spanningCoe.sum_degrees_eq_twice_card_edges
      _ = 2 * Fintype.card K.spanningCoe.edgeSet := by
        simpa using congrArg (fun n : ℕ ↦ 2 * n) K.spanningCoe.edgeFinset_card
  have hsum' : Nat.card K.verts = 2 * Nat.card K.spanningCoe.edgeSet := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact hsum
  -- Convert the finite-cardinality identity back to `Set.ncard` and the original subgraph.
  calc
    K.verts.ncard = Nat.card K.verts := by rw [Nat.card_coe_set_eq]
    _ = 2 * Nat.card K.spanningCoe.edgeSet := hsum'
    _ = 2 * K.spanningCoe.edgeSet.ncard := by rw [Nat.card_coe_set_eq]
    _ = 2 * K.edgeSet.ncard := by rw [Subgraph.edgeSet_spanningCoe]

/-- A matching on a finite vertex type covers exactly twice as many vertices as it has edges. -/
theorem ncard_verts_eq_two_mul_ncard_edgeSet [Finite V] {K : G.Subgraph}
    (hK : K.IsMatching) :
    K.verts.ncard = 2 * K.edgeSet.ncard :=
  @ncard_verts_eq_two_mul_ncard_edgeSet_of_fintype V G (Fintype.ofFinite V) K hK

end Subgraph.IsMatching

namespace Walk

variable {α : Type*} {V : Type*} {G : SimpleGraph V} {u v : V}

/-- An `M`-alternating path is a simple walk whose consecutive edges alternate between
belonging to `M` and lying outside `M`. -/
structure IsMatchingAlternating (M : G.Subgraph) (p : G.Walk u v) : Prop where
  /-- The underlying walk is a path. -/
  isPath : p.IsPath
  /-- Along the path, every internal vertex is incident to one edge from `M` and one edge outside
  `M`, equivalently the path subgraph is alternating with respect to `M`. -/
  alternating : IsAlternating p.toSubgraph.spanningCoe M.spanningCoe

/-- A path is `M`-alternating if its spanning path subgraph alternates with the spanning
graph of `M`. -/
def IsMatchingAlternating.ofIsPath {M : G.Subgraph} {p : G.Walk u v}
    (hpath : p.IsPath) (halt : IsAlternating p.toSubgraph.spanningCoe M.spanningCoe) :
    IsMatchingAlternating M p :=
  ⟨hpath, halt⟩

/-- A walk is `M`-alternating exactly when it is a path and its spanning path subgraph
is alternating with respect to the spanning graph of `M`. -/
theorem isMatchingAlternating_iff {M : G.Subgraph} {p : G.Walk u v} :
    IsMatchingAlternating M p ↔
      p.IsPath ∧ IsAlternating p.toSubgraph.spanningCoe M.spanningCoe := by
  constructor
  · intro hp
    exact ⟨hp.isPath, hp.alternating⟩
  · rintro ⟨hisPath, halt⟩
    exact IsMatchingAlternating.ofIsPath hisPath halt

/-- An `M`-augmenting path is a nonempty `M`-alternating path with both endpoints
uncovered by `M`. -/
structure IsMatchingAugmenting (M : G.Subgraph) (p : G.Walk u v) : Prop
    extends IsMatchingAlternating M p where
  /-- An augmenting path is nontrivial: it contains at least one edge. -/
  not_nil : ¬ p.Nil
  /-- The initial vertex is not covered by any edge of `M`. -/
  start_uncovered : u ∉ M.support
  /-- The terminal vertex is not covered by any edge of `M`. -/
  end_uncovered : v ∉ M.support

/-- An `M`-alternating path with at least one edge is augmenting if both endpoints lie
outside the support of `M`. -/
def IsMatchingAugmenting.ofAlternating {M : G.Subgraph} {p : G.Walk u v}
    (halt : IsMatchingAlternating M p) (hnil : ¬ p.Nil)
    (hu : u ∉ M.support) (hv : v ∉ M.support) : IsMatchingAugmenting M p :=
  ⟨halt, hnil, hu, hv⟩

/-- An augmenting walk is exactly an alternating path that contains at least one edge
and whose endpoints are outside the support of `M`. -/
theorem isMatchingAugmenting_iff {M : G.Subgraph} {p : G.Walk u v} :
    IsMatchingAugmenting M p ↔
      IsMatchingAlternating M p ∧ ¬ p.Nil ∧ u ∉ M.support ∧ v ∉ M.support := by
  constructor
  · intro hp
    exact ⟨hp.toIsMatchingAlternating, hp.not_nil, hp.start_uncovered, hp.end_uncovered⟩
  · rintro ⟨halt, hnil, hu, hv⟩
    exact IsMatchingAugmenting.ofAlternating halt hnil hu hv

/-- An augmenting path `P` for a size-`k` matching `M` has minimum `ℓ`-length if
its length is at most that of every augmenting path for any size-`k` matching. -/
@[expose] def IsMinimumLengthAugmentingPath [Preorder α]
    (k : ℕ)
    (M : G.Subgraph)
    (ℓ : ∀ {u v : V}, G.Walk u v → α)
    {u v : V} (P : G.Walk u v) : Prop :=
  M.IsMatching ∧
    M.edgeSet.ncard = k ∧
    IsMatchingAugmenting M P ∧
    ∀ (M' : G.Subgraph) {u' v' : V} (P' : G.Walk u' v'),
      M'.IsMatching →
      M'.edgeSet.ncard = k →
      IsMatchingAugmenting M' P' →
      ℓ P ≤ ℓ P'

/-- The symmetric difference of the spanning graphs of `M` and the subgraph of `p`. -/
private def augment_matching_graph (M : G.Subgraph) (p : G.Walk u v) : SimpleGraph V :=
  M.spanningCoe ∆ p.toSubgraph.spanningCoe

/-- The symmetric difference of the spanning graphs of `M` and the subgraph of `p`
is contained in the ambient graph. -/
private theorem augment_matching_graph_le (M : G.Subgraph) (p : G.Walk u v) :
    augment_matching_graph M p ≤ G := by
  dsimp [augment_matching_graph]
  exact symmDiff_le
    (show M.spanningCoe ≤ p.toSubgraph.spanningCoe ⊔ G from
      le_sup_of_le_right M.spanningCoe_le)
    (show p.toSubgraph.spanningCoe ≤ M.spanningCoe ⊔ G from
      le_sup_of_le_right p.toSubgraph.spanningCoe_le)

/-- Toggle the edges of `p` in `M` by taking the symmetric difference of their spanning
graphs. The resulting subgraph has the support of that symmetric difference as its vertex set. -/
@[expose] def augment_matching (M : G.Subgraph) (p : G.Walk u v) : G.Subgraph :=
  let H := M.spanningCoe ∆ p.toSubgraph.spanningCoe
  { verts := H.support
    Adj := H.Adj
    adj_sub := by
      intro x y h
      exact augment_matching_graph_le M p h
    edge_vert := fun h ↦ h.mem_support_left
    symm := H.symm }

/-- The spanning graph of the augmentation is the symmetric difference of the spanning
graphs of `M` and the subgraph of `p`. -/
theorem spanningCoe_augment_matching {M : G.Subgraph} {p : G.Walk u v} :
    (augment_matching M p).spanningCoe = M.spanningCoe ∆ p.toSubgraph.spanningCoe := by
  ext x y
  rfl

/-- A path vertex distinct from both endpoints occurs at an index strictly between zero
and the length of the path. -/
lemma existsInternalIndex_of_mem_support_ne_endpoints {x : V} {p : G.Walk u v} (_hp : p.IsPath)
    (hx : x ∈ p.support) (hxu : x ≠ u) (hxv : x ≠ v) :
    ∃ i, 0 < i ∧ i < p.length ∧ x = p.getVert i := by
  obtain ⟨i, hxi, hi_le⟩ := mem_support_iff_exists_getVert.mp hx
  have hi0 : 0 < i := by
    have hi_ne_zero : i ≠ 0 := by
      intro hi_zero
      apply hxu
      calc
        x = p.getVert i := hxi.symm
        _ = p.getVert 0 := by simp [hi_zero]
        _ = u := p.getVert_zero
    exact Nat.pos_iff_ne_zero.mpr hi_ne_zero
  have hil : i < p.length := by
    have hi_ne_length : i ≠ p.length := by
      intro hi_length
      apply hxv
      calc
        x = p.getVert i := hxi.symm
        _ = p.getVert p.length := by simp [hi_length]
        _ = v := p.getVert_length
    exact lt_of_le_of_ne hi_le hi_ne_length
  exact ⟨i, hi0, hil, hxi.symm⟩

/-- Toggling the edges of an augmenting path for a matching produces another matching. -/
theorem augment_matching_isMatching {M : G.Subgraph} {p : G.Walk u v}
    (hM : M.IsMatching) (hp : IsMatchingAugmenting M p) :
    (augment_matching M p).IsMatching := by
  classical
  let hpPath : p.IsPath := hp.toIsMatchingAlternating.isPath
  let hpAlt : IsAlternating p.toSubgraph.spanningCoe M.spanningCoe :=
    hp.toIsMatchingAlternating.alternating
  have hstart_uncovered : ∀ y, ¬ M.Adj u y := by
    intro y huy
    exact hp.start_uncovered (by simpa [hM.support_eq_verts] using huy.fst_mem)
  have hend_uncovered : ∀ y, ¬ M.Adj v y := by
    intro y hvy
    exact hp.end_uncovered (by simpa [hM.support_eq_verts] using hvy.fst_mem)
  intro x hx
  -- Prove uniqueness by separating off-path vertices from the three path cases.
  by_cases hxu : x = u
  · subst hxu
    use p.snd
    constructor
    · -- The first path edge is toggled into the augmented matching because
      -- `u` is uncovered in `M`.
      change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj x p.snd
      have huPath : p.toSubgraph.Adj x p.snd := p.toSubgraph_adj_snd hp.not_nil
      exact Or.inr ⟨huPath, hstart_uncovered _⟩
    · intro y hy
      -- Any augmented neighbor of the start vertex must be the unique first path neighbor.
      change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj x y at hy
      have hyPath : p.toSubgraph.Adj x y := by
        simpa [symmDiff_def, Subgraph.spanningCoe_adj, hstart_uncovered] using hy
      have hy_mem : y ∈ p.toSubgraph.neighborSet x := (p.toSubgraph.mem_neighborSet _ _).2 hyPath
      rw [hpPath.neighborSet_toSubgraph_startpoint hp.not_nil] at hy_mem
      simpa using hy_mem
  by_cases hxv : x = v
  · subst hxv
    use p.penultimate
    constructor
    · -- The endpoint case is symmetric: the last path edge is toggled into the new matching.
      change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj x p.penultimate
      have hvPath : p.toSubgraph.Adj x p.penultimate := by
        exact (p.toSubgraph_adj_penultimate hp.not_nil).symm
      exact Or.inr ⟨hvPath, hend_uncovered _⟩
    · intro y hy
      -- Any augmented neighbor of the end vertex must be the unique last path neighbor.
      change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj x y at hy
      have hyPath : p.toSubgraph.Adj x y := by
        simpa [symmDiff_def, Subgraph.spanningCoe_adj, hend_uncovered] using hy
      have hy_mem : y ∈ p.toSubgraph.neighborSet x := (p.toSubgraph.mem_neighborSet _ _).2 hyPath
      rw [hpPath.neighborSet_toSubgraph_endpoint hp.not_nil] at hy_mem
      simpa using hy_mem
  by_cases hx_path : x ∈ p.support
  · -- Internal path vertices lose their unique matched path edge and keep the opposite path edge.
    obtain ⟨i, hi0, hil, hxi⟩ :=
      existsInternalIndex_of_mem_support_ne_endpoints hpPath hx_path hxu hxv
    have hprev : p.toSubgraph.Adj x (p.getVert (i - 1)) := by
      have hmem : p.getVert (i - 1) ∈ p.toSubgraph.neighborSet x := by
        rw [hxi, hpPath.neighborSet_toSubgraph_internal (by omega) hil]
        simp
      exact (p.toSubgraph.mem_neighborSet _ _).1 hmem
    have hnext : p.toSubgraph.Adj x (p.getVert (i + 1)) := by
      have hmem : p.getVert (i + 1) ∈ p.toSubgraph.neighborSet x := by
        rw [hxi, hpPath.neighborSet_toSubgraph_internal (by omega) hil]
        simp
      exact (p.toSubgraph.mem_neighborSet _ _).1 hmem
    have hprev_ne_next : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
      intro hEq
      have := hpPath.getVert_injOn (by simp; omega) (by simp; omega) hEq
      omega
    have hAlt_local :
        M.Adj x (p.getVert (i - 1)) ↔ ¬ M.Adj x (p.getVert (i + 1)) := by
      simpa [Subgraph.spanningCoe_adj, hxi] using hpAlt hprev_ne_next hprev hnext
    by_cases hMatchedPrev : M.Adj x (p.getVert (i - 1))
    · use p.getVert (i + 1)
      constructor
      · -- The unmatched incident path edge survives the symmetric difference.
        change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj x (p.getVert (i + 1))
        have hNotMatchedNext : ¬ M.Adj x (p.getVert (i + 1)) := hAlt_local.mp hMatchedPrev
        simp [symmDiff_def, Subgraph.spanningCoe_adj, hnext, hNotMatchedNext]
      · intro y hy
        -- Any candidate from the `M` side would have to be the deleted predecessor edge.
        change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj x y at hy
        have hy' :
            M.Adj x y ∧ ¬ p.toSubgraph.Adj x y ∨
              p.toSubgraph.Adj x y ∧ ¬ M.Adj x y := by
          simpa [symmDiff_def, Subgraph.spanningCoe_adj] using hy
        rcases hy' with hyM | hyP
        · have : y = p.getVert (i - 1) :=
            (hM.eq_of_adj_left (u := x) (v := p.getVert (i - 1)) (w := y) hMatchedPrev hyM.1).symm
          subst this
          exact (hyM.2 hprev).elim
        · have hy_mem : y ∈ p.toSubgraph.neighborSet x := by
            exact (p.toSubgraph.mem_neighborSet _ _).2 hyP.1
          rw [hxi, hpPath.neighborSet_toSubgraph_internal (by omega) hil] at hy_mem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem
          rcases hy_mem with rfl | rfl
          · exact (hyP.2 hMatchedPrev).elim
          · rfl
    · use p.getVert (i - 1)
      constructor
      · -- The predecessor survives exactly when the successor is the matched edge.
        change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj x (p.getVert (i - 1))
        simp [symmDiff_def, Subgraph.spanningCoe_adj, hprev, hMatchedPrev]
      · intro y hy
        -- Any surviving augmented edge at an internal path vertex must be the predecessor now.
        change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj x y at hy
        have hMatchedNext : M.Adj x (p.getVert (i + 1)) := by
          by_contra hNotMatchedNext
          exact hMatchedPrev (hAlt_local.mpr hNotMatchedNext)
        have hy' :
            M.Adj x y ∧ ¬ p.toSubgraph.Adj x y ∨
              p.toSubgraph.Adj x y ∧ ¬ M.Adj x y := by
          simpa [symmDiff_def, Subgraph.spanningCoe_adj] using hy
        rcases hy' with hyM | hyP
        · have : y = p.getVert (i + 1) :=
            (hM.eq_of_adj_left (u := x) (v := p.getVert (i + 1)) (w := y) hMatchedNext hyM.1).symm
          subst this
          exact (hyM.2 hnext).elim
        · have hy_mem : y ∈ p.toSubgraph.neighborSet x := by
            exact (p.toSubgraph.mem_neighborSet _ _).2 hyP.1
          rw [hxi, hpPath.neighborSet_toSubgraph_internal (by omega) hil] at hy_mem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem
          rcases hy_mem with rfl | rfl
          · rfl
          · exact (hyP.2 hMatchedNext).elim
  · -- Away from the path, augmentation does not change the original matching edge.
    have hnotPath : ∀ y, ¬ p.toSubgraph.Adj x y := by
      intro y hxy
      exact hx_path (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hxy))
    have hx_support : x ∈ (M.spanningCoe ∆ p.toSubgraph.spanningCoe).support := by
      simpa [augment_matching] using hx
    obtain ⟨y, hy⟩ := hx_support
    have hyM : M.Adj x y := by
      have hPy : ¬ p.toSubgraph.Adj x y := hnotPath y
      simpa [symmDiff_def, Subgraph.spanningCoe_adj, hPy] using hy
    obtain ⟨z, hz, huniq⟩ := hM hyM.fst_mem
    use z
    constructor
    · -- The unique original matching edge survives because no path edge touches `x`.
      change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj x z
      have hPz : ¬ p.toSubgraph.Adj x z := hnotPath z
      simpa [symmDiff_def, Subgraph.spanningCoe_adj] using
        (Or.inl ⟨hz, hPz⟩ :
          (M.spanningCoe \ p.toSubgraph.spanningCoe ⊔
            p.toSubgraph.spanningCoe \ M.spanningCoe).Adj x z)
    · intro y hyAug
      -- Any augmented edge at an off-path vertex is just the original matching edge.
      change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj x y at hyAug
      have hPy : ¬ p.toSubgraph.Adj x y := hnotPath y
      have hyM' : M.Adj x y := by
        simpa [symmDiff_def, Subgraph.spanningCoe_adj, hPy] using hyAug
      exact huniq y hyM'

/-- Toggling a walk in a subgraph takes the symmetric difference of their edge sets. -/
lemma edgeSet_augment_matching {M : G.Subgraph} {p : G.Walk u v} :
    (augment_matching M p).edgeSet = M.edgeSet ∆ p.edgeSet := by
  ext e
  refine Sym2.ind ?_ e
  intro x y
  -- Expand the augmented graph definition once and read it directly on edge sets.
  have hpath : p.toSubgraph.Adj x y ↔ s(x, y) ∈ p.edges := by
    calc
      p.toSubgraph.Adj x y ↔ s(x, y) ∈ p.toSubgraph.edgeSet := by
        rw [Subgraph.mem_edgeSet]
      _ ↔ s(x, y) ∈ p.edgeSet := by rw [Walk.edgeSet_toSubgraph]
      _ ↔ s(x, y) ∈ p.edges := by rw [Walk.mem_edgeSet]
  change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj x y ↔
      M.Adj x y ∧ s(x, y) ∉ p.edges ∨ s(x, y) ∈ p.edges ∧ ¬ M.Adj x y
  simpa [hpath] using
    (show (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj x y ↔
        M.Adj x y ∧ ¬ p.toSubgraph.Adj x y ∨ p.toSubgraph.Adj x y ∧ ¬ M.Adj x y from by
      simp [symmDiff_def, Subgraph.spanningCoe_adj])

/-- On the walk, augmentation retains precisely the walk edges that were absent from `M`. -/
lemma edgeSet_augment_matching_inf_toSubgraph {M : G.Subgraph} {p : G.Walk u v} :
    ((augment_matching M p) ⊓ p.toSubgraph).edgeSet = p.edgeSet \ M.edgeSet := by
  ext e
  refine Sym2.ind ?_ e
  intro x y
  -- Restricting the symmetric difference to the path leaves the `path \ M` part.
  by_cases hxy : s(x, y) ∈ p.edgeSet
  · simp [hxy, edgeSet_augment_matching, symmDiff_def]
  · simp [hxy, edgeSet_augment_matching, symmDiff_def]

/-- The intersection of a matching and an augmenting path subgraph is a matching whose
vertices are exactly the internal path vertices. -/
lemma inf_toSubgraph_isMatching_and_verts {M : G.Subgraph} {p : G.Walk u v}
    (hM : M.IsMatching) (hp : IsMatchingAugmenting M p) :
    (M ⊓ p.toSubgraph).IsMatching ∧
      (M ⊓ p.toSubgraph).verts = p.toSubgraph.verts \ {u, v} := by
  classical
  let hpPath : p.IsPath := hp.toIsMatchingAlternating.isPath
  let hpAlt : IsAlternating p.toSubgraph.spanningCoe M.spanningCoe :=
    hp.toIsMatchingAlternating.alternating
  refine ⟨?_, ?_⟩
  · intro x hx
    have hxInf : x ∈ M.verts ∩ p.toSubgraph.verts := by
      simpa [Subgraph.verts_inf] using hx
    have hxM : x ∈ M.support := by
      simpa [hM.support_eq_verts] using hxInf.1
    have hxu : x ≠ u := by
      intro hxu
      exact hp.start_uncovered (hxu ▸ hxM)
    have hxv : x ≠ v := by
      intro hxv
      exact hp.end_uncovered (hxv ▸ hxM)
    have hxSupport : x ∈ p.support := p.mem_verts_toSubgraph.mp hxInf.2
    obtain ⟨i, hi0, hil, hxi⟩ :=
      existsInternalIndex_of_mem_support_ne_endpoints hpPath hxSupport hxu hxv
    have hprev : p.toSubgraph.Adj x (p.getVert (i - 1)) := by
      have hmem : p.getVert (i - 1) ∈ p.toSubgraph.neighborSet x := by
        rw [hxi, hpPath.neighborSet_toSubgraph_internal (by omega) hil]
        simp
      exact (p.toSubgraph.mem_neighborSet _ _).1 hmem
    have hnext : p.toSubgraph.Adj x (p.getVert (i + 1)) := by
      have hmem : p.getVert (i + 1) ∈ p.toSubgraph.neighborSet x := by
        rw [hxi, hpPath.neighborSet_toSubgraph_internal (by omega) hil]
        simp
      exact (p.toSubgraph.mem_neighborSet _ _).1 hmem
    have hprev_ne_next : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
      intro hEq
      have := hpPath.getVert_injOn (by simp; omega) (by simp; omega) hEq
      omega
    have hAlt_local :
        M.Adj x (p.getVert (i - 1)) ↔ ¬ M.Adj x (p.getVert (i + 1)) := by
      simpa [Subgraph.spanningCoe_adj, hxi] using hpAlt hprev_ne_next hprev hnext
    by_cases hMatchedPrev : M.Adj x (p.getVert (i - 1))
    · refine ⟨p.getVert (i - 1), ?_, ?_⟩
      · exact ⟨hMatchedPrev, hprev⟩
      · intro w hw
        exact
          (hM.eq_of_adj_left (u := x) (v := p.getVert (i - 1)) (w := w) hMatchedPrev hw.1).symm
    · have hMatchedNext : M.Adj x (p.getVert (i + 1)) := by
        by_contra hNotMatchedNext
        exact hMatchedPrev (hAlt_local.mpr hNotMatchedNext)
      refine ⟨p.getVert (i + 1), ?_, ?_⟩
      · exact ⟨hMatchedNext, hnext⟩
      · intro w hw
        exact
          (hM.eq_of_adj_left (u := x) (v := p.getVert (i + 1)) (w := w) hMatchedNext hw.1).symm
  · ext x
    constructor
    · intro hx
      have hxInf : x ∈ M.verts ∩ p.toSubgraph.verts := by
        simpa [Subgraph.verts_inf] using hx
      have hxM : x ∈ M.support := by
        simpa [hM.support_eq_verts] using hxInf.1
      have hxu : x ≠ u := by
        intro hxu
        exact hp.start_uncovered (hxu ▸ hxM)
      have hxv : x ≠ v := by
        intro hxv
        exact hp.end_uncovered (hxv ▸ hxM)
      -- A matched path vertex cannot be one of the uncovered endpoints.
      exact ⟨hxInf.2, by simp [hxu, hxv]⟩
    · intro hx
      have hx' := hx
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with ⟨hxPath, hxNotEnds⟩
      have hxu : x ≠ u := by
        intro hxu
        exact hxNotEnds (by simp [hxu])
      have hxv : x ≠ v := by
        intro hxv
        exact hxNotEnds (by simp [hxv])
      have hxSupport : x ∈ p.support := p.mem_verts_toSubgraph.mp hxPath
      obtain ⟨i, hi0, hil, hxi⟩ :=
        existsInternalIndex_of_mem_support_ne_endpoints hpPath hxSupport hxu hxv
      have hprev : p.toSubgraph.Adj x (p.getVert (i - 1)) := by
        have hmem : p.getVert (i - 1) ∈ p.toSubgraph.neighborSet x := by
          rw [hxi, hpPath.neighborSet_toSubgraph_internal (by omega) hil]
          simp
        exact (p.toSubgraph.mem_neighborSet _ _).1 hmem
      have hnext : p.toSubgraph.Adj x (p.getVert (i + 1)) := by
        have hmem : p.getVert (i + 1) ∈ p.toSubgraph.neighborSet x := by
          rw [hxi, hpPath.neighborSet_toSubgraph_internal (by omega) hil]
          simp
        exact (p.toSubgraph.mem_neighborSet _ _).1 hmem
      have hprev_ne_next : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
        intro hEq
        have := hpPath.getVert_injOn (by simp; omega) (by simp; omega) hEq
        omega
      have hAlt_local :
          M.Adj x (p.getVert (i - 1)) ↔ ¬ M.Adj x (p.getVert (i + 1)) := by
        simpa [Subgraph.spanningCoe_adj, hxi] using hpAlt hprev_ne_next hprev hnext
      have hxM : x ∈ M.support := by
        by_cases hMatchedPrev : M.Adj x (p.getVert (i - 1))
        · exact (Subgraph.mem_support M).2 ⟨p.getVert (i - 1), hMatchedPrev⟩
        · have hMatchedNext : M.Adj x (p.getVert (i + 1)) := by
            by_contra hNotMatchedNext
            exact hMatchedPrev (hAlt_local.mpr hNotMatchedNext)
          exact (Subgraph.mem_support M).2 ⟨p.getVert (i + 1), hMatchedNext⟩
      have hxMVert : x ∈ M.verts := by
        simpa [hM.support_eq_verts] using hxM
      -- Every internal path vertex is matched by one of the two alternating path edges.
      simpa [Subgraph.verts_inf] using And.intro hxMVert hxPath

/-- On the augmenting path, the augmented matching restricts to a matching covering
every path vertex. -/
lemma augment_matching_inf_toSubgraph_isMatching_and_verts {M : G.Subgraph} {p : G.Walk u v}
    (hM : M.IsMatching) (hp : IsMatchingAugmenting M p) :
    ((augment_matching M p) ⊓ p.toSubgraph).IsMatching ∧
      ((augment_matching M p) ⊓ p.toSubgraph).verts = p.toSubgraph.verts := by
  classical
  let hpPath : p.IsPath := hp.toIsMatchingAlternating.isPath
  let hpAlt : IsAlternating p.toSubgraph.spanningCoe M.spanningCoe :=
    hp.toIsMatchingAlternating.alternating
  let hAug : (augment_matching M p).IsMatching := augment_matching_isMatching hM hp
  have hstart_uncovered : ∀ y, ¬ M.Adj u y := by
    intro y huy
    exact hp.start_uncovered (by simpa [hM.support_eq_verts] using huy.fst_mem)
  have hend_uncovered : ∀ y, ¬ M.Adj v y := by
    intro y hvy
    exact hp.end_uncovered (by simpa [hM.support_eq_verts] using hvy.fst_mem)
  refine ⟨?_, ?_⟩
  · intro x hx
    have hxInf : x ∈ (augment_matching M p).verts ∩ p.toSubgraph.verts := by
      simpa [Subgraph.verts_inf] using hx
    by_cases hxu : x = u
    · subst x
      have huPath : p.toSubgraph.Adj u p.snd := p.toSubgraph_adj_snd hp.not_nil
      have huAug : (augment_matching M p).Adj u p.snd := by
        change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj u p.snd
        exact Or.inr ⟨huPath, hstart_uncovered _⟩
      refine ⟨p.snd, ?_, ?_⟩
      · -- The first augmented edge lies on the path and is unique at the start vertex.
        exact ⟨huAug, huPath⟩
      · intro w hw
        exact (hAug.eq_of_adj_left (u := u) (v := p.snd) (w := w) huAug hw.1).symm
    by_cases hxv : x = v
    · subst x
      have hvPath : p.toSubgraph.Adj v p.penultimate :=
        (p.toSubgraph_adj_penultimate hp.not_nil).symm
      have hvAug : (augment_matching M p).Adj v p.penultimate := by
        change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj v p.penultimate
        exact Or.inr ⟨hvPath, hend_uncovered _⟩
      refine ⟨p.penultimate, ?_, ?_⟩
      · -- The last augmented edge lies on the path and is unique at the end vertex.
        exact ⟨hvAug, hvPath⟩
      · intro w hw
        exact (hAug.eq_of_adj_left (u := v) (v := p.penultimate) (w := w) hvAug hw.1).symm
    have hxSupport : x ∈ p.support := p.mem_verts_toSubgraph.mp hxInf.2
    obtain ⟨i, hi0, hil, hxi⟩ :=
      existsInternalIndex_of_mem_support_ne_endpoints hpPath hxSupport hxu hxv
    have hprev : p.toSubgraph.Adj x (p.getVert (i - 1)) := by
      have hmem : p.getVert (i - 1) ∈ p.toSubgraph.neighborSet x := by
        rw [hxi, hpPath.neighborSet_toSubgraph_internal (by omega) hil]
        simp
      exact (p.toSubgraph.mem_neighborSet _ _).1 hmem
    have hnext : p.toSubgraph.Adj x (p.getVert (i + 1)) := by
      have hmem : p.getVert (i + 1) ∈ p.toSubgraph.neighborSet x := by
        rw [hxi, hpPath.neighborSet_toSubgraph_internal (by omega) hil]
        simp
      exact (p.toSubgraph.mem_neighborSet _ _).1 hmem
    have hprev_ne_next : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
      intro hEq
      have := hpPath.getVert_injOn (by simp; omega) (by simp; omega) hEq
      omega
    have hAlt_local :
        M.Adj x (p.getVert (i - 1)) ↔ ¬ M.Adj x (p.getVert (i + 1)) := by
      simpa [Subgraph.spanningCoe_adj, hxi] using hpAlt hprev_ne_next hprev hnext
    by_cases hMatchedPrev : M.Adj x (p.getVert (i - 1))
    · have hNotMatchedNext : ¬ M.Adj x (p.getVert (i + 1)) := hAlt_local.mp hMatchedPrev
      have hAugNext : (augment_matching M p).Adj x (p.getVert (i + 1)) := by
        change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj x (p.getVert (i + 1))
        simp [symmDiff_def, Subgraph.spanningCoe_adj, hnext, hNotMatchedNext]
      refine ⟨p.getVert (i + 1), ?_, ?_⟩
      · exact ⟨hAugNext, hnext⟩
      · intro w hw
        exact
          (hAug.eq_of_adj_left (u := x) (v := p.getVert (i + 1)) (w := w) hAugNext hw.1).symm
    · have hMatchedNext : M.Adj x (p.getVert (i + 1)) := by
        by_contra hNotMatchedNext
        exact hMatchedPrev (hAlt_local.mpr hNotMatchedNext)
      have hAugPrev : (augment_matching M p).Adj x (p.getVert (i - 1)) := by
        change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj x (p.getVert (i - 1))
        simp [symmDiff_def, Subgraph.spanningCoe_adj, hprev, hMatchedPrev]
      refine ⟨p.getVert (i - 1), ?_, ?_⟩
      · exact ⟨hAugPrev, hprev⟩
      · intro w hw
        exact
          (hAug.eq_of_adj_left (u := x) (v := p.getVert (i - 1)) (w := w) hAugPrev hw.1).symm
  · ext x
    constructor
    · intro hx
      have hxInf : x ∈ (augment_matching M p).verts ∩ p.toSubgraph.verts := by
        simpa [Subgraph.verts_inf] using hx
      exact hxInf.2
    · intro hxPath
      by_cases hxu : x = u
      · subst x
        have huAug : (augment_matching M p).Adj u p.snd := by
          -- The first path edge is toggled in because the start vertex is uncovered in `M`.
          change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj u p.snd
          have huPath : p.toSubgraph.Adj u p.snd := p.toSubgraph_adj_snd hp.not_nil
          exact Or.inr ⟨huPath, hstart_uncovered _⟩
        have huAugVert : u ∈ (augment_matching M p).verts := by
          simpa [hAug.support_eq_verts] using
            (Subgraph.mem_support (augment_matching M p)).2 ⟨p.snd, huAug⟩
        -- The augmented matching now covers the start vertex by a path edge.
        simpa [Subgraph.verts_inf] using And.intro huAugVert p.start_mem_verts_toSubgraph
      by_cases hxv : x = v
      · subst x
        have hvAug : (augment_matching M p).Adj v p.penultimate := by
          -- The last path edge is toggled in because the endpoint is uncovered in `M`.
          change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj v p.penultimate
          have hvPath : p.toSubgraph.Adj v p.penultimate :=
            (p.toSubgraph_adj_penultimate hp.not_nil).symm
          exact Or.inr ⟨hvPath, hend_uncovered _⟩
        have hvAugVert : v ∈ (augment_matching M p).verts := by
          simpa [hAug.support_eq_verts] using
            (Subgraph.mem_support (augment_matching M p)).2 ⟨p.penultimate, hvAug⟩
        -- The augmented matching now covers the end vertex by a path edge.
        simpa [Subgraph.verts_inf] using And.intro hvAugVert p.end_mem_verts_toSubgraph
      have hxSupport : x ∈ p.support := p.mem_verts_toSubgraph.mp hxPath
      obtain ⟨i, hi0, hil, hxi⟩ :=
        existsInternalIndex_of_mem_support_ne_endpoints hpPath hxSupport hxu hxv
      have hprev : p.toSubgraph.Adj x (p.getVert (i - 1)) := by
        have hmem : p.getVert (i - 1) ∈ p.toSubgraph.neighborSet x := by
          rw [hxi, hpPath.neighborSet_toSubgraph_internal (by omega) hil]
          simp
        exact (p.toSubgraph.mem_neighborSet _ _).1 hmem
      have hnext : p.toSubgraph.Adj x (p.getVert (i + 1)) := by
        have hmem : p.getVert (i + 1) ∈ p.toSubgraph.neighborSet x := by
          rw [hxi, hpPath.neighborSet_toSubgraph_internal (by omega) hil]
          simp
        exact (p.toSubgraph.mem_neighborSet _ _).1 hmem
      have hprev_ne_next : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
        intro hEq
        have := hpPath.getVert_injOn (by simp; omega) (by simp; omega) hEq
        omega
      have hAlt_local :
          M.Adj x (p.getVert (i - 1)) ↔ ¬ M.Adj x (p.getVert (i + 1)) := by
        simpa [Subgraph.spanningCoe_adj, hxi] using hpAlt hprev_ne_next hprev hnext
      have hxAugSupport : x ∈ (augment_matching M p).support := by
        by_cases hMatchedPrev : M.Adj x (p.getVert (i - 1))
        · have hNotMatchedNext : ¬ M.Adj x (p.getVert (i + 1)) := hAlt_local.mp hMatchedPrev
          have hAugNext : (augment_matching M p).Adj x (p.getVert (i + 1)) := by
            change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj x (p.getVert (i + 1))
            simp [symmDiff_def, Subgraph.spanningCoe_adj, hnext, hNotMatchedNext]
          exact (Subgraph.mem_support (augment_matching M p)).2 ⟨p.getVert (i + 1), hAugNext⟩
        · have hMatchedNext : M.Adj x (p.getVert (i + 1)) := by
            by_contra hNotMatchedNext
            exact hMatchedPrev (hAlt_local.mpr hNotMatchedNext)
          have hAugPrev : (augment_matching M p).Adj x (p.getVert (i - 1)) := by
            change (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj x (p.getVert (i - 1))
            simp [symmDiff_def, Subgraph.spanningCoe_adj, hprev, hMatchedPrev]
          exact (Subgraph.mem_support (augment_matching M p)).2 ⟨p.getVert (i - 1), hAugPrev⟩
      have hxAugVert : x ∈ (augment_matching M p).verts := by
        simpa [hAug.support_eq_verts] using hxAugSupport
      -- Each internal path vertex keeps exactly the opposite path edge after toggling.
      simpa [Subgraph.verts_inf] using And.intro hxAugVert hxPath

/-- On a finite vertex type, augmenting a matching along an augmenting path increases
the number of matched edges by exactly one. -/
theorem ncard_edgeSet_augment_matching {M : G.Subgraph} {p : G.Walk u v} [Finite V]
    (hM : M.IsMatching) (hp : IsMatchingAugmenting M p) :
    (augment_matching M p).edgeSet.ncard = M.edgeSet.ncard + 1 := by
  classical
  let Kold : G.Subgraph := M ⊓ p.toSubgraph
  let Knew : G.Subgraph := augment_matching M p ⊓ p.toSubgraph
  obtain ⟨hKoldMatch, hKoldVerts⟩ := inf_toSubgraph_isMatching_and_verts (M := M) (p := p) hM hp
  obtain ⟨hKnewMatch, hKnewVerts⟩ := augment_matching_inf_toSubgraph_isMatching_and_verts (M := M) (p := p) hM hp
  have hKoldCount : Kold.verts.ncard = 2 * Kold.edgeSet.ncard := by
    simpa [Kold] using hKoldMatch.ncard_verts_eq_two_mul_ncard_edgeSet
  have hKnewCount : Knew.verts.ncard = 2 * Knew.edgeSet.ncard := by
    simpa [Knew] using hKnewMatch.ncard_verts_eq_two_mul_ncard_edgeSet
  let hpPath : p.IsPath := hp.toIsMatchingAlternating.isPath
  have huv : u ≠ v := by
    intro huvEq
    have hlen : 0 < p.length := Walk.not_nil_iff_lt_length.mp hp.not_nil
    have hidx : (0 : ℕ) = p.length := by
      apply hpPath.getVert_injOn
      · simp [Set.mem_ofPred_eq]
      · simp [Set.mem_ofPred_eq]
      · calc
          p.getVert 0 = u := p.getVert_zero
          _ = v := huvEq
          _ = p.getVert p.length := p.getVert_length.symm
    omega
  have hpair_subset : ({u, v} : Set V) ⊆ p.toSubgraph.verts := by
    intro x hx
    have hx' : x = u ∨ x = v := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hx
    rcases hx' with rfl | rfl
    · exact p.start_mem_verts_toSubgraph
    · exact p.end_mem_verts_toSubgraph
  have hVertsJump : Kold.verts.ncard + 2 = Knew.verts.ncard := by
    -- The augmented path piece picks up exactly the two uncovered endpoints.
    calc
      Kold.verts.ncard + 2 = (p.toSubgraph.verts \ {u, v}).ncard + ({u, v} : Set V).ncard := by
        rw [hKoldVerts, Set.ncard_pair huv]
      _ = p.toSubgraph.verts.ncard := Set.ncard_sdiff_add_ncard_of_subset hpair_subset
      _ = Knew.verts.ncard := by rw [hKnewVerts]
  have hPathEdges : Knew.edgeSet.ncard = Kold.edgeSet.ncard + 1 := by
    -- Converting the vertex jump through the matching-count lemma yields one extra path edge.
    omega
  have hMdecomp : Kold.edgeSet.ncard + (M.edgeSet \ p.edgeSet).ncard = M.edgeSet.ncard := by
    -- Split the original matching into its on-path and off-path parts.
    simpa [Kold, Walk.edgeSet_toSubgraph] using
      (Set.ncard_inter_add_ncard_sdiff_eq_ncard M.edgeSet p.edgeSet)
  have hAugdecomp :
      Knew.edgeSet.ncard + ((augment_matching M p).edgeSet \ p.edgeSet).ncard =
        (augment_matching M p).edgeSet.ncard := by
    -- Split the augmented matching the same way and then compare the off-path part.
    simpa [Knew, Walk.edgeSet_toSubgraph] using
      (Set.ncard_inter_add_ncard_sdiff_eq_ncard (augment_matching M p).edgeSet p.edgeSet)
  have hOffPath :
      (augment_matching M p).edgeSet \ p.edgeSet = M.edgeSet \ p.edgeSet := by
    -- Compare the off-path edge sets directly after normalizing the symmetric
    -- difference on edge sets instead of chasing support facts through `spanningCoe`.
    ext e
    refine Sym2.ind ?_ e
    intro x y
    by_cases hxy : s(x, y) ∈ p.edgeSet
    · simp [hxy, edgeSet_augment_matching, symmDiff_def]
    · simp [hxy, edgeSet_augment_matching, symmDiff_def]
  have hAugdecomp' :
      (augment_matching M p).edgeSet.ncard =
        Knew.edgeSet.ncard + (M.edgeSet \ p.edgeSet).ncard := by
    rw [← hAugdecomp, hOffPath]
  have hMdecomp' : M.edgeSet.ncard = Kold.edgeSet.ncard + (M.edgeSet \ p.edgeSet).ncard := by
    exact hMdecomp.symm
  -- The path piece gains one edge and the off-path piece is unchanged.
  omega

end Walk

namespace Subgraph

section

variable {α : Type*} {V : Type*} [Finite V] {G : SimpleGraph V} [Preorder α]

/-- Let `M` be a minimum-weight matching of cardinality `k` and `P` a minimum-length
augmenting path among those based at size-`k` matchings. A matching `N` of cardinality
`k + 1` with weight `matchingWeight w M + ℓ P` is minimum-weight at cardinality `k + 1`
if every competing matching of that cardinality has weight given by a size-`k`
matching's weight plus the length of an augmenting path for that matching. -/
theorem IsMinimumWeightMatchingOfCardinality.succ_of_shortestAugmentingPath
    {k : ℕ} {M N : G.Subgraph} {u v : V}
    [AddCommMonoid α] [AddLeftMono α] [AddRightMono α]
    (w : Sym2 V → α)
    (ℓ : ∀ {x y : V}, G.Walk x y → α)
    (P : G.Walk u v)
    (hM : IsMinimumWeightMatchingOfCardinality w k M)
    (hP : Walk.IsMinimumLengthAugmentingPath k M ℓ P)
    (hN_matching : N.IsMatching)
    (hN_card : N.edgeSet.ncard = k + 1)
    (hN_weight : matchingWeight w N = matchingWeight w M + ℓ P)
    (hcompare :
      ∀ N' : G.Subgraph,
        N'.IsMatching →
        N'.edgeSet.ncard = k + 1 →
          ∃ (u' v' : V) (P' : G.Walk u' v') (M' : G.Subgraph),
            Walk.IsMatchingAugmenting M' P' ∧
              M'.IsMatching ∧
              M'.edgeSet.ncard = k ∧
              matchingWeight w N' = matchingWeight w M' + ℓ P') :
    IsMinimumWeightMatchingOfCardinality w (k + 1) N := by
  rcases hP with ⟨_, _, _, hP_shortest⟩
  refine ⟨hN_matching, hN_card, ?_⟩
  intro N' hN'_matching hN'_card
  -- Compare the competing matching to `M` through its augmenting-path decomposition.
  obtain ⟨_, _, P', M', hP'_aug, hM'_matching, hM'_card, hN'_weight⟩ :=
    hcompare N' hN'_matching hN'_card
  -- Minimality of `M` and of `P` gives the two inequalities that drive the weight comparison.
  have hM_le : matchingWeight w M ≤ matchingWeight w M' :=
    hM.minimum M' hM'_matching hM'_card
  have hP_le : ℓ P ≤ ℓ P' :=
    hP_shortest M' P' hM'_matching hM'_card hP'_aug
  -- Rewriting both size-`k + 1` matchings by their comparison formulas reduces the claim to
  -- adding the size-`k` and path-length inequalities.
  calc
    matchingWeight w N = matchingWeight w M + ℓ P := hN_weight
    _ ≤ matchingWeight w M' + ℓ P' := add_le_add hM_le hP_le
    _ = matchingWeight w N' := hN'_weight.symm

end

end Subgraph

variable {V : Type*} {G : SimpleGraph V} {U W : Set V}

/-- Every edge of a matching in a bipartite graph has a unique endpoint on the chosen side of the bipartition. -/
theorem existsUnique_side_vertex_of_edge {M : G.Subgraph}
    (hUW : G.IsBipartiteWith U W) (hM : M.IsMatching) (e : M.edgeSet) :
    ∃! u : ↥(U ∩ M.verts), hM.toEdge ⟨u.1, u.2.2⟩ = e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h v w =>
      have hvw : M.Adj v w := by
        simpa [Subgraph.mem_edgeSet] using he
      rcases hUW.mem_of_adj hvw.adj_sub with hleft | hright
      · refine ⟨⟨v, ⟨hleft.1, hvw.fst_mem⟩⟩, ?_, ?_⟩
        · -- The chosen left endpoint maps back to the original edge.
          exact hM.toEdge_eq_of_adj hvw
        · intro u hu
          apply Subtype.ext
          have hu_mem : u.1 ∈ ((⟨s(v, w), hvw⟩ : M.edgeSet) : Sym2 V) := by
            simpa [hu] using hM.mem_coe_toEdge u.2.2
          rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
          · rfl
          · exfalso
            exact (Set.disjoint_left.mp hUW.disjoint u.2.1) hleft.2
      · refine ⟨⟨w, ⟨hright.2, hvw.snd_mem⟩⟩, ?_, ?_⟩
        · -- If the right endpoint lies in `U`, reverse the edge before using `toEdge_eq_of_adj`.
          simpa [Subgraph.mem_edgeSet, Sym2.eq_swap] using hM.toEdge_eq_of_adj hvw.symm
        · intro u hu
          apply Subtype.ext
          have hu_mem : u.1 ∈ ((⟨s(v, w), hvw⟩ : M.edgeSet) : Sym2 V) := by
            simpa [hu] using hM.mem_coe_toEdge u.2.2
          rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
          · exfalso
            exact (Set.disjoint_left.mp hUW.disjoint u.2.1) hright.1
          · rfl

/-- The matched vertices on one side of a bipartite matching are sent bijectively to the edge set by the matching-edge map. -/
theorem matching_side_bijective {M : G.Subgraph}
    (hUW : G.IsBipartiteWith U W) (hM : M.IsMatching) :
    Function.Bijective (fun u : ↥(U ∩ M.verts) ↦ hM.toEdge ⟨u.1, u.2.2⟩) := by
  classical
  constructor
  · intro u u' huu'
    -- Uniqueness of the side-endpoint for a fixed edge gives injectivity.
    have hUnique := existsUnique_side_vertex_of_edge hUW hM (hM.toEdge ⟨u.1, u.2.2⟩)
    exact hUnique.unique rfl huu'.symm
  · intro e
    -- Surjectivity comes from choosing the unique side-endpoint of each edge.
    refine ⟨Classical.choose (existsUnique_side_vertex_of_edge hUW hM e), ?_⟩
    exact (Classical.choose_spec (existsUnique_side_vertex_of_edge hUW hM e)).1

/-- If a bipartite graph with sides `U` and `W` has a perfect matching, then the two sides have the same cardinality. -/
theorem bipartition_encard_eq_of_exists_perfect_matching
    (hUW : G.IsBipartiteWith U W)
    (hex : ∃ M : G.Subgraph, M.IsPerfectMatching) :
    U.encard = W.encard := by
  obtain ⟨M, hM⟩ := hex
  -- Count each side by identifying it with the edge set of the perfect matching.
  have hLeft :
      U.encard = M.edgeSet.encard := by
    simpa [hM.2.verts_eq_univ, Set.inter_univ] using
      Set.encard_congr (Equiv.ofBijective _ (matching_side_bijective hUW hM.1))
  have hRight :
      W.encard = M.edgeSet.encard := by
    simpa [hM.2.verts_eq_univ, Set.inter_univ] using
      Set.encard_congr
        (Equiv.ofBijective _ (matching_side_bijective hUW.symm hM.1))
  exact hLeft.trans hRight.symm

namespace Subgraph

variable {M : G.Subgraph} {n : ℕ}

/-- For a covered bipartition whose sides both have cardinality `n`, a matching is perfect exactly when it has `n` edges. -/
theorem is_perfect_matching_iff_card_edge_set_eq
    [Finite V]
    (hUW : G.IsBipartiteWith U W) (hcover : U ∪ W = Set.univ)
    (hU : U.ncard = n) (hW : W.ncard = n) (hM : M.IsMatching) :
    M.IsPerfectMatching ↔ M.edgeSet.ncard = n := by
  constructor
  · intro hPerfect
    -- A perfect matching saturates all of `U`, so the side-edge bijection counts exactly `n` edges.
    calc
      M.edgeSet.ncard = (U ∩ M.verts).ncard := by
        simpa using
          (Nat.card_congr
            (Equiv.ofBijective _ (matching_side_bijective hUW hM))).symm
      _ = U.ncard := by simp [hPerfect.2.verts_eq_univ]
      _ = n := hU
  · intro hCard
    -- Equality of side counts forces every vertex on each side to be matched.
    have hLeftCount : (U ∩ M.verts).ncard = n := by
      calc
        (U ∩ M.verts).ncard = M.edgeSet.ncard := by
          simpa using
            Nat.card_congr
              (Equiv.ofBijective _ (matching_side_bijective hUW hM))
        _ = n := hCard
    have hRightCount : (W ∩ M.verts).ncard = n := by
      calc
        (W ∩ M.verts).ncard = M.edgeSet.ncard := by
          simpa using
            Nat.card_congr
              (Equiv.ofBijective _ (matching_side_bijective hUW.symm hM))
        _ = n := hCard
    have hUeq : U ∩ M.verts = U := by
      -- The matched vertices on `U` have the same cardinality as `U`, so no left vertex is missed.
      apply Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      rw [hU, hLeftCount]
    have hWeq : W ∩ M.verts = W := by
      -- The same counting argument applies on the right side.
      apply Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      rw [hW, hRightCount]
    have hUsubset : U ⊆ M.verts := by
      intro u hu
      have : u ∈ U ∩ M.verts := by
        rw [hUeq]
        exact hu
      exact this.2
    have hWsubset : W ⊆ M.verts := by
      intro w hw
      have : w ∈ W ∩ M.verts := by
        rw [hWeq]
        exact hw
      exact this.2
    refine ⟨hM, ?_⟩
    intro v
    have hv : v ∈ U ∪ W := by
      simp [hcover]
    rcases hv with hvU | hvW
    · exact hUsubset hvU
    · exact hWsubset hvW


section Cardinality

open Walk (IsMatchingAugmenting)

/-- An edge belongs to the symmetric difference of the spanning edge sets of two subgraphs
exactly when it belongs to precisely one of the subgraphs. -/
lemma mem_symmDiff_spanningCoe_iff {M N : Subgraph G} {v w : V} :
    s(v, w) ∈ M.spanningCoe.edgeSet ∆ N.spanningCoe.edgeSet ↔
      (M.Adj v w ∨ N.Adj v w) ∧ ¬ (M.Adj v w ∧ N.Adj v w) := by
  -- Expand the symmetric-difference edge predicate to the xor description used in the source proof.
  constructor
  · intro h
    simp [symmDiff_def, Subgraph.mem_edgeSet] at h
    rcases h with ⟨hMvw, hNvw⟩ | ⟨hNvw, hMvw⟩
    · exact ⟨Or.inl hMvw, fun hBoth ↦ hNvw hBoth.2⟩
    · exact ⟨Or.inr hNvw, fun hBoth ↦ hMvw hBoth.1⟩
  · intro h
    rcases h.1 with hMvw | hNvw
    · exact Or.inl ⟨hMvw, fun hNvw ↦ h.2 ⟨hMvw, hNvw⟩⟩
    · exact Or.inr ⟨hNvw, fun hMvw ↦ h.2 ⟨hMvw, hNvw⟩⟩

/-- The symmetric difference of two matchings is alternating with respect to the first
matching. -/
lemma IsMatching.isAlternating_symmDiff_left {M N : Subgraph G}
    (hM : M.IsMatching) (hN : N.IsMatching) :
    (M.spanningCoe ∆ N.spanningCoe).IsAlternating M.spanningCoe := by
  intro v w w' hww' hvw hvw'
  -- Two distinct symmetric-difference neighbors of one vertex cannot both come from the same
  -- matching, because matchings give each vertex a unique incident edge.
  have hxor : (M.Adj v w ∨ N.Adj v w) ∧ ¬ (M.Adj v w ∧ N.Adj v w) := by
    simpa [Subgraph.mem_edgeSet] using
      (mem_symmDiff_spanningCoe_iff (M := M) (N := N) (v := v) (w := w)).mp hvw
  have hxor' : (M.Adj v w' ∨ N.Adj v w') ∧ ¬ (M.Adj v w' ∧ N.Adj v w') := by
    simpa [Subgraph.mem_edgeSet] using
      (mem_symmDiff_spanningCoe_iff (M := M) (N := N) (v := v) (w := w')).mp hvw'
  have hM_iff : M.Adj v w ↔ ¬ M.Adj v w' := by
    constructor
    · intro hMv hMw'
      exact hww' (hM.eq_of_adj_left hMv hMw')
    · intro hnot
      rcases hxor.1 with hMv | hNv
      · exact hMv
      · exfalso
        have hNw' : ¬ N.Adj v w' := by
          intro hNw'
          exact hww' (hN.eq_of_adj_left hNv hNw')
        rcases hxor'.1 with hMw' | hNalt
        · exact hnot hMw'
        · exact hNw' hNalt
  simpa [Subgraph.spanningCoe_adj] using hM_iff

/-- Every vertex of the symmetric difference of two matchings on a finite vertex type
has at most two neighbors. -/
lemma IsMatching.ncard_neighborSet_symmDiff_le_two [Finite V] {M N : Subgraph G}
    (hM : M.IsMatching) (hN : N.IsMatching) (v : V) :
    ((M.spanningCoe ∆ N.spanningCoe).neighborSet v).ncard ≤ 2 := by
  classical
  by_contra hgt
  have hthree : 2 < ((M.spanningCoe ∆ N.spanningCoe).neighborSet v).ncard := by
    exact lt_of_not_ge hgt
  obtain ⟨w, hw, w', hw', z, hz, hww', hwz, hw'z⟩ :=
    (Set.two_lt_ncard (s := (M.spanningCoe ∆ N.spanningCoe).neighborSet v)).mp hthree
  have halt := hM.isAlternating_symmDiff_left hN
  have hmww' : M.spanningCoe.Adj v w ↔ ¬ M.spanningCoe.Adj v w' := halt hww' hw hw'
  have hmwz : M.spanningCoe.Adj v w ↔ ¬ M.spanningCoe.Adj v z := halt hwz hw hz
  have hmw'z : M.spanningCoe.Adj v w' ↔ ¬ M.spanningCoe.Adj v z := halt hw'z hw' hz
  by_cases hMw : M.spanningCoe.Adj v w
  · have hMw' : ¬ M.spanningCoe.Adj v w' := (hmww'.mp hMw)
    have hMz : ¬ M.spanningCoe.Adj v z := (hmwz.mp hMw)
    have hMw'' : M.spanningCoe.Adj v w' := hmw'z.mpr hMz
    exact hMw' hMw''
  · have hMw' : M.spanningCoe.Adj v w' := by
      by_contra hMw''
      exact hMw (hmww'.mpr hMw'')
    have hMz : M.spanningCoe.Adj v z := by
      by_contra hMz'
      exact hMw (hmwz.mpr hMz')
    exact hw'z (hM.eq_of_adj_left hMw' hMz)

/-- Augmenting a matching along an augmenting path in a finite graph yields a matching
with strictly more edges. -/
lemma exists_larger_matching_of_augmenting_path [Finite V] {M : Subgraph G} (hM : M.IsMatching)
    {u v : V} {p : G.Walk u v} (hp : IsMatchingAugmenting M p) :
    ∃ N : Subgraph G, N.IsMatching ∧ M.edgeSet.ncard < N.edgeSet.ncard := by
  let N := Walk.augment_matching M p
  have hN : N.IsMatching := Walk.augment_matching_isMatching hM hp
  have hcard : N.edgeSet.ncard = M.edgeSet.ncard + 1 := by
    simpa [N] using Walk.ncard_edgeSet_augment_matching (M := M) (p := p) hM hp
  refine ⟨N, hN, ?_⟩
  -- The augmented matching has exactly one more edge, hence in particular strictly more edges.
  omega

/-- Every internal vertex of a path in the symmetric difference of two matchings belongs
to the vertex sets of both matchings. -/
lemma mem_verts_and_mem_verts_of_internal_symmDiff_path {M N : Subgraph G} (hM : M.IsMatching)
    (hN : N.IsMatching) {u v x : V}
    {p : (M.spanningCoe ∆ N.spanningCoe).Walk u v} (hp : p.IsPath)
    (hx : x ∈ p.support) (hxu : x ≠ u) (hxv : x ≠ v) :
    x ∈ M.verts ∧ x ∈ N.verts := by
  obtain ⟨i, hi0, hil, hxi⟩ :=
    Walk.existsInternalIndex_of_mem_support_ne_endpoints hp hx hxu hxv
  have hprev : (M.spanningCoe ∆ N.spanningCoe).Adj x (p.getVert (i - 1)) := by
    have hmem : p.getVert (i - 1) ∈ p.toSubgraph.neighborSet x := by
      rw [hxi, hp.neighborSet_toSubgraph_internal (by omega) hil]
      simp
    exact (p.toSubgraph.mem_neighborSet _ _).mp hmem |>.adj_sub
  have hnext : (M.spanningCoe ∆ N.spanningCoe).Adj x (p.getVert (i + 1)) := by
    have hmem : p.getVert (i + 1) ∈ p.toSubgraph.neighborSet x := by
      rw [hxi, hp.neighborSet_toSubgraph_internal (by omega) hil]
      simp
    exact (p.toSubgraph.mem_neighborSet _ _).mp hmem |>.adj_sub
  have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
    intro heq
    have hi := hp.getVert_injOn (by simp; omega) (by simp; omega) heq
    omega
  have halt := hM.isAlternating_symmDiff_left hN hne hprev hnext
  have hprevXor := (mem_symmDiff_spanningCoe_iff (M := M) (N := N)).mp
    ((M.spanningCoe ∆ N.spanningCoe).mem_edgeSet.mpr hprev)
  have hnextXor := (mem_symmDiff_spanningCoe_iff (M := M) (N := N)).mp
    ((M.spanningCoe ∆ N.spanningCoe).mem_edgeSet.mpr hnext)
  -- Alternation selects the `M`-edge; the xor descriptions put the other edge in `N`.
  by_cases hMprev : M.Adj x (p.getVert (i - 1))
  · have hMnext : ¬ M.Adj x (p.getVert (i + 1)) := halt.mp hMprev
    have hNnext : N.Adj x (p.getVert (i + 1)) := by
      rcases hnextXor.1 with hMnext' | hNnext
      · exact (hMnext hMnext').elim
      · exact hNnext
    exact ⟨M.edge_vert hMprev, N.edge_vert hNnext⟩
  · have hMnext : M.Adj x (p.getVert (i + 1)) := by
      by_contra hMnext
      exact hMprev (halt.mpr hMnext)
    have hNprev : N.Adj x (p.getVert (i - 1)) := by
      rcases hprevXor.1 with hMprev' | hNprev
      · exact (hMprev hMprev').elim
      · exact hNprev
    exact ⟨M.edge_vert hMnext, N.edge_vert hNprev⟩

/-- A vertex with a singleton neighborhood in the symmetric difference of two matchings
belongs to the vertex set of exactly one matching. -/
lemma mem_diff_verts_or_of_neighborSet_symmDiff_eq_singleton {M N : Subgraph G} (hM : M.IsMatching)
    (hN : N.IsMatching) {x y : V}
    (hneighbors : (M.spanningCoe ∆ N.spanningCoe).neighborSet x = {y}) :
    x ∈ M.verts \ N.verts ∨ x ∈ N.verts \ M.verts := by
  have hxy : (M.spanningCoe ∆ N.spanningCoe).Adj x y := by
    have : y ∈ (M.spanningCoe ∆ N.spanningCoe).neighborSet x := by
      rw [hneighbors]
      simp
    exact this
  have hxor := (mem_symmDiff_spanningCoe_iff (M := M) (N := N)).mp
    ((M.spanningCoe ∆ N.spanningCoe).mem_edgeSet.mpr hxy)
  rcases hxor.1 with hMxy | hNxy
  · refine Or.inl ⟨M.edge_vert hMxy, ?_⟩
    intro hxN
    obtain ⟨z, hNxz, -⟩ := hN hxN
    have hzy : z = y := by
      by_cases hMxz : M.Adj x z
      · exact hM.eq_of_adj_left hMxz hMxy
      · have hHz : (M.spanningCoe ∆ N.spanningCoe).Adj x z := by
          simp [symmDiff_def, Subgraph.spanningCoe_adj, hNxz, hMxz]
        have hz : z ∈ ({y} : Set V) := by
          rw [← hneighbors]
          exact hHz
        simpa using hz
    subst z
    exact hxor.2 ⟨hMxy, hNxz⟩
  · refine Or.inr ⟨N.edge_vert hNxy, ?_⟩
    intro hxM
    obtain ⟨z, hMxz, -⟩ := hM hxM
    have hzy : z = y := by
      by_cases hNxz : N.Adj x z
      · exact hN.eq_of_adj_left hNxz hNxy
      · have hHz : (M.spanningCoe ∆ N.spanningCoe).Adj x z := by
          simp [symmDiff_def, Subgraph.spanningCoe_adj, hMxz, hNxz]
        have hz : z ∈ ({y} : Set V) := by
          rw [← hneighbors]
          exact hHz
        simpa using hz
    subst z
    exact hxor.2 ⟨hMxz, hNxy⟩

/-- If a finite graph has a matching with strictly more edges than `M`, then `M` has
an augmenting path. -/
lemma exists_augmenting_path_of_exists_larger_matching [Finite V] {M N : Subgraph G}
    (hM : M.IsMatching) (hN : N.IsMatching) (hMN : M.edgeSet.ncard < N.edgeSet.ncard) :
    ∃ (u v : V) (p : G.Walk u v), IsMatchingAugmenting M p := by
  classical
  let H : SimpleGraph V := M.spanningCoe ∆ N.spanningCoe
  have hHalt : H.IsAlternating M.spanningCoe := by
    simpa [H] using hM.isAlternating_symmDiff_left hN
  have hHdeg : ∀ v : V, (H.neighborSet v).ncard ≤ 2 := by
    intro v
    simpa [H] using hM.ncard_neighborSet_symmDiff_le_two hN v
  have hMverts : M.verts.ncard = 2 * M.edgeSet.ncard :=
    hM.ncard_verts_eq_two_mul_ncard_edgeSet
  have hNverts : N.verts.ncard = 2 * N.edgeSet.ncard :=
    hN.ncard_verts_eq_two_mul_ncard_edgeSet
  have hVertsLt : M.verts.ncard < N.verts.ncard := by
    omega
  have hDiffLt :
      (M.verts \ N.verts).ncard < (N.verts \ M.verts).ncard :=
    (Set.ncard_lt_ncard_iff_ncard_sdiff_lt_ncard_sdiff).mp hVertsLt
  obtain ⟨c, hc⟩ := exists_connectedComponent_ncard_inter_lt H hDiffLt
  have hNOnlyPos : 0 < ((N.verts \ M.verts) ∩ c.supp).ncard :=
    lt_of_le_of_lt (Nat.zero_le _) hc
  obtain ⟨u, hu⟩ := (Set.ncard_pos).mp hNOnlyPos
  obtain ⟨w, hNuw, -⟩ := hN hu.1.1
  have hMnone : ∀ z, ¬ M.Adj u z := by
    intro z hMuz
    exact hu.1.2 (M.edge_vert hMuz)
  have huNeighbors : H.neighborSet u = {w} := by
    ext z
    constructor
    · intro hHz
      have hxor := (mem_symmDiff_spanningCoe_iff (M := M) (N := N)).mp
        (H.mem_edgeSet.mpr hHz)
      rcases hxor.1 with hMuz | hNuz
      · exact (hMnone z hMuz).elim
      · simpa using hN.eq_of_adj_left hNuz hNuw
    · intro hzw
      have hEq : z = w := by simpa using hzw
      subst z
      have hmem := (mem_symmDiff_spanningCoe_iff (M := M) (N := N)).mpr
        ⟨Or.inr hNuw, fun hBoth ↦ hMnone w hBoth.1⟩
      exact H.mem_edgeSet.mp hmem
  -- The selected `N`-surplus component contains the leaf `u`; a maximal path from it spans the
  -- component and exposes the only other possible exceptional vertex at its far endpoint.
  obtain ⟨v, p, hp, hpNotNil, hpVerts, hvNeighbors⟩ :=
    exists_spanning_path_of_neighborSet_eq_singleton hHdeg huNeighbors
  have hcomponent : H.connectedComponentMk u = c := hu.2
  rw [hcomponent] at hpVerts
  have hvExclusive : v ∈ M.verts \ N.verts ∨ v ∈ N.verts \ M.verts := by
    apply mem_diff_verts_or_of_neighborSet_symmDiff_eq_singleton hM hN
    simpa [H] using hvNeighbors
  have hvNOnly : v ∈ N.verts \ M.verts := by
    rcases hvExclusive with hvMOnly | hvNOnly
    · exfalso
      have hNOnlyEq : (N.verts \ M.verts) ∩ c.supp = {u} := by
        apply Set.Subset.antisymm
        · intro x hx
          have hxSupport : x ∈ p.support := by
            apply p.mem_verts_toSubgraph.mp
            rw [hpVerts]
            exact hx.2
          by_cases hxu : x = u
          · simp [hxu]
          by_cases hxv : x = v
          · subst x
            exact (hvMOnly.2 hx.1.1).elim
          have hBoth : x ∈ M.verts ∧ x ∈ N.verts := by
            apply mem_verts_and_mem_verts_of_internal_symmDiff_path hM hN hp hxSupport hxu hxv
          exact (hx.1.2 hBoth.1).elim
        · intro x hx
          have hxu : x = u := by simpa using hx
          subst x
          exact hu
      have hvComponent : v ∈ c.supp := by
        rw [← hpVerts]
        exact p.mem_verts_toSubgraph.mpr p.end_mem_support
      have hMOnlyPos : 0 < ((M.verts \ N.verts) ∩ c.supp).ncard :=
        (Set.ncard_pos).mpr ⟨v, hvMOnly, hvComponent⟩
      rw [hNOnlyEq] at hc
      simp only [Set.ncard_singleton] at hc
      omega
    · exact hvNOnly
  have hHG : H ≤ G := by
    dsimp [H]
    exact symmDiff_le
      (show M.spanningCoe ≤ N.spanningCoe ⊔ G from le_sup_of_le_right M.spanningCoe_le)
      (show N.spanningCoe ≤ M.spanningCoe ⊔ G from le_sup_of_le_right N.spanningCoe_le)
  let q : G.Walk u v := p.mapLe hHG
  have hqPath : q.IsPath := by
    simpa [q] using hp.mapLe hHG
  have hqAlt : q.toSubgraph.spanningCoe.IsAlternating M.spanningCoe := by
    apply hHalt.mono
    intro x y hxy
    have hqxy : q.toSubgraph.Adj x y := by
      simpa [Subgraph.spanningCoe_adj] using hxy
    have hpxy : p.toSubgraph.Adj x y := by
      simpa [q] using (Walk.adj_toSubgraph_mapLe hHG).mp hqxy
    exact hpxy.adj_sub
  have hqMatchingAlt : Walk.IsMatchingAlternating M q := ⟨hqPath, hqAlt⟩
  have hqNotNil : ¬ q.Nil := by
    dsimp [q, Walk.mapLe]
    intro hqNil
    exact hpNotNil (Iff.mp (Walk.nil_map_iff (f := SimpleGraph.Hom.ofLE hHG)) hqNil)
  have huUncovered : u ∉ M.support := by
    simpa [hM.support_eq_verts] using hu.1.2
  have hvUncovered : v ∉ M.support := by
    simpa [hM.support_eq_verts] using hvNOnly.2
  -- Mapping along `H ≤ G` preserves the path and its support, so the endpoint and alternation
  -- facts assemble directly into the required augmenting path.
  exact ⟨u, v, q, Walk.IsMatchingAugmenting.ofAlternating hqMatchingAlt hqNotNil
    huUncovered hvUncovered⟩

/-- A matching of `G` has maximum cardinality when no other matching of `G` uses more edges. -/
@[mk_iff]
structure IsMaximumCardinalityMatching [Finite V] (M : Subgraph G) : Prop where
  /-- The subgraph is a matching. -/
  isMatching : M.IsMatching
  /-- Every matching of the ambient graph has at most as many edges as `M`. -/
  maximum (N : Subgraph G) (_ : N.IsMatching) : N.edgeSet.ncard ≤ M.edgeSet.ncard

/-- A subgraph has maximum matching cardinality exactly when it is a matching and every
matching has at most as many edges. -/
add_decl_doc isMaximumCardinalityMatching_iff

/-- A matching in a finite graph has maximum cardinality if every matching has at most
as many edges. -/
def IsMaximumCardinalityMatching.ofIsMatching [Finite V] {M : G.Subgraph}
    (hM : M.IsMatching)
    (hmax : ∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ M.edgeSet.ncard) :
    M.IsMaximumCardinalityMatching :=
  ⟨hM, hmax⟩

/-- A finite graph admits a maximum-cardinality matching. -/
theorem exists_isMaximumCardinalityMatching [Finite V] :
    ∃ M : G.Subgraph, M.IsMaximumCardinalityMatching := by
  classical
  have hbot : (⊥ : G.Subgraph).IsMatching := by
    intro v hv
    simp at hv
  let admissible : Set G.Subgraph := {M | M.IsMatching}
  have hadmissible : admissible.Nonempty := ⟨⊥, hbot⟩
  obtain ⟨M, hM, hmax⟩ :=
    admissible.exists_max_image (fun M ↦ M.edgeSet.ncard) (Set.toFinite _) hadmissible
  exact ⟨M, IsMaximumCardinalityMatching.ofIsMatching hM (fun N hN ↦ hmax N hN)⟩

/-- A matching `M` in a finite graph has maximum cardinality if and only if there is no
`M`-augmenting path. -/
theorem matching_has_maximum_cardinality_iff_no_augmenting_path [Finite V] {M : Subgraph G}
    (hM : M.IsMatching) :
    M.IsMaximumCardinalityMatching ↔
      ¬ ∃ (u v : V) (p : G.Walk u v), IsMatchingAugmenting M p := by
  constructor
  · intro hmax hAug
    rcases hAug with ⟨u, v, p, hp⟩
    -- An augmenting path produces a larger matching, contradicting maximality.
    rcases exists_larger_matching_of_augmenting_path hM hp with ⟨N, hN, hlt⟩
    exact Nat.not_lt_of_ge (hmax.maximum N hN) hlt
  · intro hNoAug
    refine ⟨hM, ?_⟩
    intro N hN
    by_contra hle
    have hlt : M.edgeSet.ncard < N.edgeSet.ncard := lt_of_not_ge hle
    -- Any strictly larger matching yields an augmenting path.
    exact hNoAug (exists_augmenting_path_of_exists_larger_matching hM hN hlt)

end Cardinality

end Subgraph
end SimpleGraph
