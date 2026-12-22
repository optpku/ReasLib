/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cyclic indexing of cycle graph edges

For a cycle graph on `n ≥ 3` vertices, the edge indexed by `j : Fin n`
joins `j` to its cyclic successor. The module characterizes incidence
with that edge and proves that this indexing is a bijection, so the
graph has exactly `n` edges. Two vertices are adjacent precisely when
one is the cyclic successor of the other.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 4.
-/

public section

namespace SimpleGraph

variable {n : ℕ}

/-- Consecutive vertices in a cycle graph are adjacent. -/
lemma cycleGraph_adj_finRotate (hcycle_len : 3 ≤ n) (j : Fin n) :
    (cycleGraph n).Adj j (finRotate n j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hcycle_len
  -- Consecutive vertices differ by one in the cycle graph.
  rw [SimpleGraph.cycleGraph_adj']
  right
  rw [finRotate_apply]
  simp [Nat.mod_eq_of_lt (by omega : 1 < 3 + m)]

/-- The canonical edge ordering of `cycleGraph n` sends `j` to the edge joining it to
`finRotate n j`. -/
@[expose] def cycleGraphEdge (hcycle_len : 3 ≤ n) (j : Fin n) : (cycleGraph n).edgeSet :=
  ⟨s(j, finRotate n j), cycleGraph_adj_finRotate hcycle_len j⟩

/-- The canonical cycle edge is incident exactly to its two endpoints. -/
lemma cycleGraphEdge_mem_incidenceSet_iff (hcycle_len : 3 ≤ n) (i j : Fin n) :
    ↑(cycleGraphEdge hcycle_len j) ∈ (cycleGraph n).incidenceSet i ↔
      i = j ∨ i = finRotate n j := by
  -- The edge is literally the unordered pair `{j, j + 1}`.
  rw [SimpleGraph.edge_mem_incidenceSet_iff]
  exact Sym2.mem_iff

/-- A two-step rotation on `Fin (m + 3)` has no fixed points. -/
private lemma finRotate_twice_ne {m : ℕ} (j : Fin (m + 3)) :
    finRotate (m + 3) (finRotate (m + 3) j) ≠ j := by
  intro h
  let two : Fin (m + 3) := ⟨2, by omega⟩
  -- Rewrite the double rotation as addition by `2` in the cyclic order.
  have hcycle : j + two = j := by
    change finCycle two j = j
    calc
      finCycle two j = ((finRotate (m + 3))^[2]) j := by
        rw [finCycle_eq_finRotate_iterate]
      _ = finRotate (m + 3) (finRotate (m + 3) j) := rfl
      _ = j := h
  have hval : (j + two).val = j.val := congrArg Fin.val hcycle
  rw [Fin.val_add_eq_ite] at hval
  by_cases hwrap : m + 3 ≤ j.val + two.val
  · simp [hwrap, two] at hval
    omega
  · simp [hwrap, two] at hval

/-- Consecutive-edge indexing is injective for cycles of length at least three. -/
lemma cycleGraphEdge_injective (hcycle_len : 3 ≤ n) :
    Function.Injective (cycleGraphEdge (n := n) hcycle_len) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hcycle_len
  have hn : n = m + 3 := by omega
  subst hn
  intro j k hjk
  -- Swapped endpoints would give a fixed point of the double rotation.
  have hs : s(j, finRotate (m + 3) j) = s(k, finRotate (m + 3) k) := by
    exact congrArg Subtype.val hjk
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨hjk', _⟩ | ⟨hjk', hkj'⟩
  · exact hjk'
  · have htwo : finRotate (m + 3) (finRotate (m + 3) j) = j := by
      calc
        finRotate (m + 3) (finRotate (m + 3) j) = finRotate (m + 3) k := by
          rw [hkj']
        _ = j := hjk'.symm
    exfalso
    exact (finRotate_twice_ne j) htwo

/-- A cycle with at least three vertices has as many edges as vertices. -/
lemma cycleGraph_card_edgeSet (hcycle_len : 3 ≤ n) :
    Fintype.card ((cycleGraph n).edgeSet) = n := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hcycle_len
  have hn : n = m + 3 := by omega
  subst hn
  have hdeg : ∀ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 := by
    intro v
    simpa using (SimpleGraph.cycleGraph_degree_three_le (n := m) (v := v))
  -- The degree-sum formula identifies the total degree with twice the number of edges.
  have hdouble : 2 * Fintype.card ((cycleGraph (m + 3)).edgeSet) = 2 * (m + 3) := by
    calc
      2 * Fintype.card ((cycleGraph (m + 3)).edgeSet) =
          ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v := by
            calc
              _ = 2 * (cycleGraph (m + 3)).edgeFinset.card := by
                rw [(cycleGraph (m + 3)).edgeFinset_card]
              _ = ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v := by
                symm
                exact (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
      _ = 2 * (m + 3) := by
        simp [hdeg, Fintype.card_fin, Nat.mul_comm]
  omega

/-- The consecutive-edge map is a bijection from `Fin n` to the edge set
of the cycle graph. -/
lemma cycleGraphEdge_bijective (hcycle_len : 3 ≤ n) :
    Function.Bijective (cycleGraphEdge (n := n) hcycle_len) := by
  -- Combine injectivity with the edge-count equality from the cycle degree sum.
  exact
    (Fintype.bijective_iff_injective_and_card (cycleGraphEdge (n := n) hcycle_len)).2
      ⟨cycleGraphEdge_injective (n := n) hcycle_len,
        by simpa using (cycleGraph_card_edgeSet (n := n) hcycle_len).symm⟩

/-- The equivalence from cyclic vertex indices to edges joining each vertex to its successor. -/
noncomputable def cycleGraphEdgeEquiv (hcycle_len : 3 ≤ n) : Fin n ≃ (cycleGraph n).edgeSet :=
  Equiv.ofBijective _ (cycleGraphEdge_bijective (n := n) hcycle_len)

/-- The cycle edge equivalence sends an index to its consecutive edge. -/
@[simp] lemma cycleGraphEdgeEquiv_apply (hcycle_len : 3 ≤ n) (j : Fin n) :
    cycleGraphEdgeEquiv hcycle_len j = cycleGraphEdge hcycle_len j := by
  unfold cycleGraphEdgeEquiv
  rfl

/-- Cycle-graph adjacency is exactly cyclic successor or predecessor. -/
lemma cycleGraph_adj_iff_finRotate {n : ℕ} (hcycle_len : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ j = finRotate n i ∨ i = finRotate n j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hcycle_len
  constructor
  · intro hij
    rw [SimpleGraph.cycleGraph_adj'] at hij
    rcases hij with hij | hij
    · right
      have hij' : i - j = (1 : Fin (3 + m)) := by
        apply Fin.ext
        simpa [Nat.mod_eq_of_lt (by omega : 1 < 3 + m)] using hij
      rw [sub_eq_iff_eq_add] at hij'
      simpa [add_comm] using hij'
    · left
      have hij' : j - i = (1 : Fin (3 + m)) := by
        apply Fin.ext
        simpa [Nat.mod_eq_of_lt (by omega : 1 < 3 + m)] using hij
      rw [sub_eq_iff_eq_add] at hij'
      simpa [add_comm] using hij'
  · rintro (rfl | rfl)
    · rw [SimpleGraph.cycleGraph_adj']
      right
      have hsub : finRotate (3 + m) i - i = (1 : Fin (3 + m)) := by
        rw [sub_eq_iff_eq_add]
        simp [add_comm, finRotate_apply]
      simp [Nat.mod_eq_of_lt (by omega : 1 < 3 + m)]
    · rw [SimpleGraph.cycleGraph_adj']
      left
      have hsub : finRotate (3 + m) j - j = (1 : Fin (3 + m)) := by
        rw [sub_eq_iff_eq_add]
        simp [add_comm, finRotate_apply]
      simp [Nat.mod_eq_of_lt (by omega : 1 < 3 + m)]

/-- Every stable set of `C₅` has cardinality at most `2`. -/
lemma cycleGraph_five_indep_card_le_two
    (s : Finset (Fin 5)) (hs : (cycleGraph 5).IsIndepSet s) :
    s.card ≤ 2 := by
  revert hs s
  decide

end SimpleGraph
