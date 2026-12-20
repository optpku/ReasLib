/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Spanning cycles and Hamiltonian cycles

A finite connected non-bipartite graph whose non-isolated vertices have degree
two admits a cycle whose edges give the entire graph. A cycle with this spanning
property is Hamiltonian under the same connectivity and non-bipartiteness
hypotheses. Conversely, when a Hamiltonian cycle gives the entire graph, indexing
its vertices in cyclic order yields an isomorphism with the cycle graph of the
same length.
-/

public section

namespace SimpleGraph

/-- A connected non-bipartite graph whose non-isolated vertices all have degree two
has a cycle walk whose spanning graph is the whole graph. -/
lemma exists_spanning_cycle_of_connected_isCycles {W : Type*}
    [Finite W] (H : SimpleGraph W) [DecidableEq W] [DecidableRel H.Adj]
    (hconn : H.Connected) (hnon : ¬ H.IsBipartite) (hcyc : H.IsCycles) :
    ∃ v, ∃ p : H.Walk v v, p.IsCycle ∧ p.toSubgraph.spanningCoe = H := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hedge : H.edgeSet.Nonempty := by
    by_contra hedge
    let c : H.Coloring Bool :=
      SimpleGraph.Coloring.mk
        (fun _ ↦ false)
        (by
          intro x y hxy
          exact False.elim (hedge ⟨s(x, y), H.mem_edgeSet.mpr hxy⟩))
    exact hnon c.colorable
  rcases hedge with ⟨e, he⟩
  induction e using Sym2.ind with
  | h v w =>
      let c : H.ConnectedComponent := H.connectedComponentMk v
      have hv : v ∈ c.supp := by
        simpa [c] using
          (SimpleGraph.ConnectedComponent.connectedComponentMk_mem (G := H) (v := v))
      have hneigh : (H.neighborSet v).Nonempty := ⟨w, by simpa using he⟩
      have hc_supp : c.supp = Set.univ := by
        ext x
        constructor
        · intro _
          simp
        · intro _
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
          simpa [c] using
            (SimpleGraph.ConnectedComponent.sound (G := H) (hconn x v))
      obtain ⟨p, hpCycle, hpVerts⟩ :=
        SimpleGraph.IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
          (G := H) (v := v) (c := c) hcyc hv hneigh
      refine ⟨v, p, hpCycle, ?_⟩
      have hpVertsUniv : p.toSubgraph.verts = Set.univ := by
        simpa [hc_supp] using hpVerts
      -- Once the cycle support is all vertices, the cycle walk's spanning graph is exactly `H`.
      ext x y
      constructor
      · intro hxy
        have hx : x ∈ p.toSubgraph.verts := by
          rw [hpVertsUniv]
          simp
        exact
          (SimpleGraph.Walk.IsCycle.adj_toSubgraph_iff_of_isCycles
            (G := H) (p := p) hpCycle hcyc hx y).1
            (by simpa [SimpleGraph.Subgraph.spanningCoe_adj] using hxy)
      · intro hxy
        have hx : x ∈ p.toSubgraph.verts := by
          rw [hpVertsUniv]
          simp
        exact
          (by
            simpa [SimpleGraph.Subgraph.spanningCoe_adj] using
              (SimpleGraph.Walk.IsCycle.adj_toSubgraph_iff_of_isCycles
                (G := H) (p := p) hpCycle hcyc hx y).2 hxy)

/-- A spanning cycle in a connected non-bipartite graph meets every
vertex, because every vertex is incident to some edge of the spanning cycle subgraph. -/
private lemma mem_support_of_cycle_spanning_eq {W : Type*} (H : SimpleGraph W)
    [Finite W] [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (hconn : H.Connected) (hnon : ¬ H.IsBipartite) {v : W} {p : H.Walk v v}
    (hpSpan : p.toSubgraph.spanningCoe = H) :
    ∀ w : W, w ∈ p.support := by
  intro w
  have hnontriv : Nontrivial W := by
    by_contra hsub
    exact hnon (@IsTree.of_subsingleton W hconn.nonempty
      (not_nontrivial_iff_subsingleton.mp hsub) H).isBipartite
  obtain ⟨x, hwx⟩ := hconn.preconnected.exists_adj_of_nontrivial w
  have hspanAdj : p.toSubgraph.spanningCoe.Adj w x := by
    simpa [hpSpan] using hwx
  have hsubAdj : p.toSubgraph.Adj w x := by
    simpa [SimpleGraph.Subgraph.spanningCoe_adj] using hspanAdj
  -- Any endpoint of an edge in the walk subgraph lies on the walk support.
  exact SimpleGraph.Walk.mem_support_of_adj_toSubgraph hsubAdj

/-- A cycle walk spanning the whole connected non-bipartite graph is a
Hamiltonian cycle once its tail is recognized as a path through every vertex. -/
lemma isHamiltonianCycle_of_spanning_eq {W : Type*} (H : SimpleGraph W)
    [Finite W] [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (hconn : H.Connected) (hnon : ¬ H.IsBipartite) {v : W} {p : H.Walk v v}
    (hpCycle : p.IsCycle) (hpSpan : p.toSubgraph.spanningCoe = H) :
    p.IsHamiltonianCycle := by
  have htailPath : p.tail.IsPath := by
    cases p with
    | nil =>
        exact False.elim (hpCycle.not_nil SimpleGraph.Walk.nil_nil)
    | @cons a b c hab q =>

        simpa using (SimpleGraph.Walk.cons_isCycle_iff (p := q) hab).1 hpCycle |>.1
  have htailMem : ∀ w : W, w ∈ p.tail.support := by
    intro w
    by_cases hwv : w = v
    · subst w
      have hvTail : v ∈ p.support.tail := by
        simpa using SimpleGraph.Walk.end_mem_tail_support (p := p) hpCycle.not_nil
      simpa [SimpleGraph.Walk.support_tail_of_not_nil (p := p) hpCycle.not_nil] using hvTail
    · have hwSupport : w ∈ p.support :=
        mem_support_of_cycle_spanning_eq (H := H) hconn hnon hpSpan w
      have hwTail : w ∈ p.support.tail := by
        have hwCons : w ∈ v :: p.support.tail := by
          rw [SimpleGraph.Walk.cons_tail_support (p := p)]
          exact hwSupport
        rcases List.mem_cons.1 hwCons with hEq | hTail
        · exact False.elim (hwv hEq)
        · exact hTail
      simpa [SimpleGraph.Walk.support_tail_of_not_nil (p := p) hpCycle.not_nil] using hwTail
  refine ⟨hpCycle, ?_⟩
  -- Once every vertex is in the tail support, the tail is Hamiltonian by the path criterion.
  exact htailPath.isHamiltonian_of_mem htailMem

/-- In cyclic indexing, subtraction has value `1` precisely at an ordinary successor or
when the last index wraps to zero. -/
private lemma finSubValOne {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) :
    (a - b).val = 1 ↔ a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val + 1 = n) := by
  by_cases h : b ≤ a
  · rw [Fin.sub_val_of_le h]
    have := a.isLt
    have := b.isLt
    change b.val ≤ a.val at h
    omega
  · have hab : a < b := lt_of_not_ge h
    rw [Fin.coe_sub_iff_lt.mpr hab]
    have := b.isLt
    change a.val < b.val at hab
    omega

/-- At the initial vertex of a Hamiltonian cycle, adjacency in the walk
subgraph agrees with adjacency in the corresponding cycle graph. -/
private lemma cycleWalkSubgraph_adj_iff_cycleGraph_zeroIndex {W : Type*} (H : SimpleGraph W)
    [Finite W] [Fintype W] [DecidableEq W] [DecidableRel H.Adj] {v : W} {p : H.Walk v v}
    (hpHam : p.IsHamiltonianCycle) (zero : Fin p.length) (hzero : (zero : ℕ) = 0)
    (hgetVert_eq_iff : ∀ {k l : Fin p.length}, p.getVert k = p.getVert l ↔ k = l)
    (j : Fin p.length) :
    p.toSubgraph.Adj (p.getVert zero) (p.getVert j) ↔ (cycleGraph p.length).Adj zero j := by
  have hlen : 3 ≤ p.length := hpHam.isCycle.three_le_length
  have hpos : 0 < p.length := by omega
  let zeroIndex : Fin p.length := ⟨0, hpos⟩
  have hval_zeroIndex : (zeroIndex : ℕ) = 0 := rfl
  have hzero_eq : zero = zeroIndex := by
    apply Fin.ext
    simpa [zeroIndex] using hzero
  subst zero
  let oneIndex : Fin p.length := ⟨1, by omega⟩
  have hval_oneIndex : (oneIndex : ℕ) = 1 := rfl
  let lastIndex : Fin p.length := ⟨p.length - 1, by omega⟩
  have hval_lastIndex : (lastIndex : ℕ) = p.length - 1 := rfl
  have hzero_vert : p.getVert zeroIndex = v := by
    simp [zeroIndex]
  constructor
  · intro hij
    rw [← Subgraph.mem_neighborSet, hzero_vert,
      hpHam.isCycle.neighborSet_toSubgraph_endpoint] at hij
    have hj_cases : j = oneIndex ∨ j = lastIndex := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Walk.snd, Walk.penultimate] at hij
      rcases hij with hj1 | hjlast
      · exact Or.inl ((hgetVert_eq_iff).1 (by simpa [oneIndex, Walk.snd] using hj1))
      · exact Or.inr ((hgetVert_eq_iff).1 (by simpa [lastIndex, Walk.penultimate] using hjlast))
    rw [SimpleGraph.cycleGraph_adj']
    rcases hj_cases with hj1 | hjlast
    · right
      subst j
      have hsub : oneIndex - zeroIndex = oneIndex := by
        apply Fin.ext
        rw [hval_oneIndex, finSubValOne (n := p.length) (by omega)]; omega
      simpa [oneIndex, zeroIndex, Nat.mod_eq_of_lt (by omega : 1 < p.length)] using
        congrArg Fin.val hsub
    · left
      subst j
      have hsub : zeroIndex - lastIndex = oneIndex := by
        apply Fin.ext
        rw [hval_oneIndex, finSubValOne (n := p.length) (by omega)]; omega
      simpa [oneIndex, zeroIndex, Nat.mod_eq_of_lt (by omega : 1 < p.length)] using
        congrArg Fin.val hsub
  · intro hij
    rw [SimpleGraph.cycleGraph_adj'] at hij
    have hendpoint :
        p.toSubgraph.neighborSet (p.getVert zeroIndex) = {p.snd, p.penultimate} := by
      simpa [zeroIndex] using hpHam.isCycle.neighborSet_toSubgraph_endpoint (p := p)
    rw [← Subgraph.mem_neighborSet, hendpoint]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Walk.snd, Walk.penultimate]
    rcases hij with hij | hij
    · right
      have hjlast : j = lastIndex := by
        apply Fin.ext
        simp only [finSubValOne (n := p.length) (by omega)] at *; omega
      simpa [lastIndex, Walk.penultimate] using (hgetVert_eq_iff).2 hjlast
    · left
      have hjone : j = oneIndex := by
        apply Fin.ext
        simp only [finSubValOne (n := p.length) (by omega)] at *; omega
      simpa [oneIndex, Walk.snd] using (hgetVert_eq_iff).2 hjone

/-- At a non-initial vertex of a Hamiltonian cycle, adjacency in the
walk subgraph agrees with adjacency in the corresponding cycle graph. -/
private lemma cycleWalkSubgraph_adj_iff_cycleGraph_nonzeroIndex {W : Type*} (H : SimpleGraph W)
    [Finite W] [Fintype W] [DecidableEq W] [DecidableRel H.Adj] {v : W} {p : H.Walk v v}
    (hpHam : p.IsHamiltonianCycle) (zero i j : Fin p.length) (hi0 : (i : ℕ) ≠ 0)
    (hgetVert_eq_iff : ∀ {k l : Fin p.length}, p.getVert k = p.getVert l ↔ k = l)
    (hgetVert_eq_start_iff : ∀ {k : Fin p.length}, p.getVert k = v ↔ k = zero) :
    p.toSubgraph.Adj (p.getVert i) (p.getVert j) ↔ (cycleGraph p.length).Adj i j := by
  have hlen : 3 ≤ p.length := hpHam.isCycle.three_le_length
  have hzeroIndex : zero.val = 0 := by
    have h : (⟨0, by omega⟩ : Fin p.length) = zero := hgetVert_eq_start_iff.mp (by simp)
    exact (congrArg Fin.val h).symm
  let oneIndex : Fin p.length := ⟨1, by omega⟩
  have hval_oneIndex : (oneIndex : ℕ) = 1 := rfl
  constructor
  · intro hij
    rw [← Subgraph.mem_neighborSet,
      hpHam.isCycle.neighborSet_toSubgraph_internal hi0 (by omega)] at hij
    rw [SimpleGraph.cycleGraph_adj']
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hij
    rcases hij with hij | hij
    · let iprev : Fin p.length := ⟨(i : ℕ) - 1, by omega⟩
      have hprevVal : iprev.val = i.val - 1 := rfl
      have hjprev : j = iprev := (hgetVert_eq_iff).1 (by simpa [iprev] using hij)
      subst j
      left
      have hsub : i - iprev = oneIndex := by
        apply Fin.ext
        rw [hval_oneIndex, finSubValOne (n := p.length) (by omega)]; omega
      simpa [oneIndex, Nat.mod_eq_of_lt (by omega : 1 < p.length)] using congrArg Fin.val hsub
    · by_cases hinext : (i : ℕ) + 1 < p.length
      · let inext : Fin p.length := ⟨(i : ℕ) + 1, hinext⟩
        have hnextVal : inext.val = i.val + 1 := rfl
        have hjnext : j = inext := (hgetVert_eq_iff).1 (by simpa [inext] using hij)
        subst j
        right
        have hsub : inext - i = oneIndex := by
          apply Fin.ext
          rw [hval_oneIndex, finSubValOne (n := p.length) (by omega)]; omega
        simpa [oneIndex, Nat.mod_eq_of_lt (by omega : 1 < p.length)] using congrArg Fin.val hsub
      · have hi_last : (i : ℕ) + 1 = p.length := by omega
        have hjzero : j = zero := (hgetVert_eq_start_iff).1 (by simpa [hi_last] using hij)
        subst j
        right
        have hsub : zero - i = oneIndex := by
          apply Fin.ext
          rw [hval_oneIndex, finSubValOne (n := p.length) (by omega)]; omega
        simpa [oneIndex, Nat.mod_eq_of_lt (by omega : 1 < p.length)] using congrArg Fin.val hsub
  · intro hij
    rw [SimpleGraph.cycleGraph_adj'] at hij
    rw [← Subgraph.mem_neighborSet,
      hpHam.isCycle.neighborSet_toSubgraph_internal hi0 (by omega)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hij with hij | hij
    · left
      let iprev : Fin p.length := ⟨(i : ℕ) - 1, by omega⟩
      have hval_iprev : (iprev : ℕ) = (i : ℕ) - 1 := rfl
      have hjprev : j = iprev := by
        apply Fin.ext
        simp only [finSubValOne (n := p.length) (by omega)] at *; omega
      simpa [iprev] using (hgetVert_eq_iff).2 hjprev
    · by_cases hinext : (i : ℕ) + 1 < p.length
      · right
        let inext : Fin p.length := ⟨(i : ℕ) + 1, hinext⟩
        have hval_inext : (inext : ℕ) = (i : ℕ) + 1 := rfl
        have hjnext : j = inext := by
          apply Fin.ext
          simp only [finSubValOne (n := p.length) (by omega)] at *; omega
        simpa [inext] using (hgetVert_eq_iff).2 hjnext
      · right
        have hi_last : (i : ℕ) + 1 = p.length := by omega
        have hjzero : j = zero := by
          apply Fin.ext
          simp only [finSubValOne (n := p.length) (by omega)] at *; omega
        rw [hjzero]
        simpa [hi_last] using (hgetVert_eq_start_iff).2 rfl

/-- A spanning Hamiltonian cycle expresses adjacency in the walk order
as cyclic successor or predecessor. -/
lemma hamiltonianCycleSpanning_adj_iff_finRotate {W : Type*} (H : SimpleGraph W)
    [Finite W] [Fintype W] [DecidableEq W] [DecidableRel H.Adj] {v : W} {p : H.Walk v v}
    (hpHam : p.IsHamiltonianCycle) (hpSpan : p.toSubgraph.spanningCoe = H) (i j : Fin p.length) :
    H.Adj (p.getVert i) (p.getVert j) ↔ j = finRotate p.length i ∨ i = finRotate p.length j := by
  classical
  have hlen : 3 ≤ p.length := hpHam.isCycle.three_le_length
  have hpos : 0 < p.length := by omega
  let zero : Fin p.length := ⟨0, hpos⟩
  have hgetVert_inj :
      Function.Injective (fun k : Fin p.length ↦ p.getVert k) := by
    intro k l hkl
    apply Fin.ext
    exact hpHam.isCycle.getVert_injOn'
      (by simpa using Nat.le_pred_of_lt k.is_lt)
      (by simpa using Nat.le_pred_of_lt l.is_lt)
      hkl
  have hgetVert_eq_iff {k l : Fin p.length} :
      p.getVert k = p.getVert l ↔ k = l := by
    constructor
    · intro hkl
      exact hgetVert_inj hkl
    · intro hkl
      simpa [hkl]
  have hgetVert_eq_start_iff {k : Fin p.length} :
      p.getVert k = v ↔ k = zero := by
    constructor
    · intro hk
      rcases (hpHam.isCycle.getVert_endpoint_iff (i := k) (by omega)).1 (by simpa using hk) with
        hk0 | hklen
      · exact Fin.ext (by simpa [zero] using hk0)
      · exact False.elim (Nat.ne_of_lt k.is_lt hklen)
    · intro hk
      simpa [hk, zero]
  have hsub :
      p.toSubgraph.Adj (p.getVert i) (p.getVert j) ↔ (cycleGraph p.length).Adj i j := by
    by_cases hi0 : i = zero
    · rw [hi0]
      have hzero : ((zero : Fin p.length) : ℕ) = 0 := by
        simp [zero]
      exact cycleWalkSubgraph_adj_iff_cycleGraph_zeroIndex
        (H := H) hpHam zero hzero hgetVert_eq_iff j
    · have hi0_val : (i : ℕ) ≠ 0 := by
          intro hi
          apply hi0
          apply Fin.ext
          simpa [zero] using hi
      exact cycleWalkSubgraph_adj_iff_cycleGraph_nonzeroIndex
        (H := H) hpHam zero i j hi0_val hgetVert_eq_iff hgetVert_eq_start_iff
  have hmain : H.Adj (p.getVert i) (p.getVert j) ↔ (cycleGraph p.length).Adj i j := by
    have hsub' :
        p.toSubgraph.spanningCoe.Adj (p.getVert i) (p.getVert j) ↔
          (cycleGraph p.length).Adj i j := by
      simpa [SimpleGraph.Subgraph.spanningCoe_adj] using hsub
    simpa [hpSpan] using hsub'

  exact hmain.trans (cycleGraph_adj_iff_finRotate (n := p.length) hlen i j)

/-- A spanning Hamiltonian cycle identifies the graph with the
corresponding cycle graph indexed by the walk order, omitting the repeated final base vertex. -/
private lemma hamiltonianCycleSpanning_map_rel_iff {W : Type*} (H : SimpleGraph W)
    [Finite W] [Fintype W] [DecidableEq W] [DecidableRel H.Adj] {v : W} {p : H.Walk v v}
    (hpHam : p.IsHamiltonianCycle) (hpSpan : p.toSubgraph.spanningCoe = H)
    (ρ : Fin p.length ≃ W) (hρ : ∀ i : Fin p.length, ρ i = p.getVert i) :
    ∀ a b, H.Adj a b ↔ (cycleGraph p.length).Adj (ρ.symm a) (ρ.symm b) := by
  have hlen : 3 ≤ p.length := hpHam.isCycle.three_le_length
  intro a b
  let i : Fin p.length := ρ.symm a
  let j : Fin p.length := ρ.symm b
  have hH :
      H.Adj (p.getVert i) (p.getVert j) ↔
        j = finRotate p.length i ∨ i = finRotate p.length j := by
    exact hamiltonianCycleSpanning_adj_iff_finRotate (H := H) hpHam hpSpan i j
  have hCycle :
      (cycleGraph p.length).Adj i j ↔
        j = finRotate p.length i ∨ i = finRotate p.length j := by
    exact cycleGraph_adj_iff_finRotate (n := p.length) hlen i j
  have hmain : H.Adj (p.getVert i) (p.getVert j) ↔ (cycleGraph p.length).Adj i j := by
    exact hH.trans hCycle.symm
  have ha : p.getVert i = a := by
    rw [← hρ i]
    exact Equiv.apply_symm_apply ρ a
  have hb : p.getVert j = b := by
    rw [← hρ j]
    exact Equiv.apply_symm_apply ρ b
  simpa [ha, hb, i, j] using hmain

/-- A spanning Hamiltonian cycle identifies the graph with the
corresponding cycle graph indexed by the walk order, omitting the repeated final base vertex. -/
noncomputable def hamiltonianCycleSpanningIsoCycleGraph {W : Type*} (H : SimpleGraph W)
    [Finite W] [Fintype W] [DecidableEq W] [DecidableRel H.Adj] {v : W} {p : H.Walk v v}
    (hpHam : p.IsHamiltonianCycle) (hpSpan : p.toSubgraph.spanningCoe = H) :
    H ≃g cycleGraph p.length := by
  classical
  have hgetVert_inj :
      Function.Injective (fun i : Fin p.length ↦ p.getVert i) := by
    intro i j hij
    apply Fin.ext
    exact hpHam.isCycle.getVert_injOn'
      (by simpa using Nat.le_pred_of_lt i.is_lt)
      (by simpa using Nat.le_pred_of_lt j.is_lt)
      hij
  have hgetVert_bij :
      Function.Bijective (fun i : Fin p.length ↦ p.getVert i) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ?_
    refine ⟨hgetVert_inj, ?_⟩
    simpa using hpHam.length_eq
  let ρ : Fin p.length ≃ W := Equiv.ofBijective (fun i : Fin p.length ↦ p.getVert i) hgetVert_bij
  have hρ : ∀ i : Fin p.length, ρ i = p.getVert i := by
    intro i
    rfl
  refine { toEquiv := ρ.symm, map_rel_iff' := ?_ }
  intro a b
  simpa [ρ] using (hamiltonianCycleSpanning_map_rel_iff (H := H) hpHam hpSpan ρ hρ a b).symm

end SimpleGraph
