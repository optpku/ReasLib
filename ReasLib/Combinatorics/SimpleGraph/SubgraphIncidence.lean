/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Subgraph incidence vectors

A subgraph determines a zero-one vector indexed by the edges of its
ambient graph. Summing the real vector over all edges counts the edges
of the subgraph. Summing over the ambient edges induced by a vertex
subset counts the subgraph edges induced by that subset. The vector
is nonnegative and is the coordinatewise cast of an integer vector.
The module also characterizes the edges induced by the complement of
a connected component.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 4.
-/

public section

namespace SimpleGraph.Subgraph

/-- The `0,1` incidence vector of a subgraph in the ambient edge coordinates of `G`. -/
@[expose] noncomputable def edgeIncidenceVector {V : Type*} {G : SimpleGraph V}
    (R : Type*) [Zero R] [One R] (M : G.Subgraph) : G.edgeSet → R :=
  fun e ↦ @ite R (e.1 ∈ M.edgeSet) (Classical.propDecidable _) 1 0

open scoped Classical in
/-- The incidence coordinate is one for an edge of the subgraph and zero otherwise. -/
@[simp] theorem edgeIncidenceVector_apply {V : Type*} {G : SimpleGraph V}
    (R : Type*) [Zero R] [One R] (M : G.Subgraph) (e : G.edgeSet) :
    M.edgeIncidenceVector R e = if e.1 ∈ M.edgeSet then 1 else 0 :=
  rfl

open scoped BigOperators Classical in
/-- Summing a subgraph incidence vector over all edge coordinates counts
the edges of the subgraph. -/
lemma sum_edgeIncidenceVector
    {V : Type*} {G : SimpleGraph V} [Fintype V] (M : G.Subgraph) :
    (∑ e : G.edgeSet, (M.edgeIncidenceVector ℝ) e) = (Fintype.card M.edgeSet : ℝ) := by
  classical
  have hfilter :
      ((Finset.univ.filter fun e : G.edgeSet ↦ e.1 ∈ M.edgeSet).card : ℝ) =
        Fintype.card M.edgeSet := by
    calc
      ((Finset.univ.filter fun e : G.edgeSet ↦ e.1 ∈ M.edgeSet).card : ℝ) =
          (Fintype.card {e : G.edgeSet // e.1 ∈ M.edgeSet} : ℝ) := by
            exact congrArg (fun n : ℕ ↦ (n : ℝ))
              ((Fintype.card_of_subtype
                (Finset.univ.filter fun e : G.edgeSet ↦ e.1 ∈ M.edgeSet)
                (by
                  intro e
                  simp)).symm)
      _ = Fintype.card M.edgeSet := by
          exact congrArg (fun n : ℕ ↦ (n : ℝ)) <| Fintype.card_congr
            { toFun := fun e ↦ ⟨e.1.1, e.2⟩
              invFun := fun e ↦ ⟨⟨e.1, M.edgeSet_subset e.2⟩, e.2⟩
              left_inv := by
                intro e
                cases e
                rfl
              right_inv := by
                intro e
                cases e
                rfl }
  -- The coordinate sum is the sum of a `0/1` indicator function over `G.edgeSet`.
  calc
    (∑ e : G.edgeSet, (M.edgeIncidenceVector ℝ) e) =
        (∑ e : G.edgeSet, if e.1 ∈ M.edgeSet then (1 : ℝ) else 0) := by
          simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply]
    _ = ((Finset.univ.filter fun e : G.edgeSet ↦ e.1 ∈ M.edgeSet).card : ℝ) := by
          simp
    _ = Fintype.card M.edgeSet := hfilter

end SimpleGraph.Subgraph

namespace SimpleGraph

open scoped BigOperators Classical

variable {V : Type*}

noncomputable section

/-- The endpoints of an edge form the corresponding two-element
finset. -/
lemma edge_toFinset_eq_pair (G : SimpleGraph V) (e : G.edgeSet) :
    ((e : Sym2 V).toFinset) = {e.1.out.1, e.1.out.2} := by
  -- Rewrite the edge through its canonical `Sym2.out` endpoints before taking `toFinset`.
  calc
    ((e : Sym2 V).toFinset) = (s(e.1.out.1, e.1.out.2)).toFinset := by
      simp [e.1.out_eq]
    _ = {e.1.out.1, e.1.out.2} := Sym2.toFinset_mk_eq

section
variable (G : SimpleGraph V) [Fintype V]

/-- The edge coordinates of the subgraph induced on `U`. -/
@[expose] def inducedEdgeCoordFinset (U : Set V) : Finset G.edgeSet :=
  Finset.univ.filter fun e ↦ (e : Sym2 V) ∈ ((⊤ : G.Subgraph).induce U).edgeSet

/-- Membership in `G.inducedEdgeCoordFinset U` is induced-edge membership. -/
theorem mem_inducedEdgeCoordFinset_iff {U : Set V} {e : G.edgeSet} :
    e ∈ G.inducedEdgeCoordFinset U ↔ (e : Sym2 V) ∈ ((⊤ : G.Subgraph).induce U).edgeSet := by
  simp [inducedEdgeCoordFinset]

end

/-- An induced edge is characterized by both canonical endpoints lying
in the chosen vertex set. -/
lemma mem_inducedEdgeFinset_endpoints_iff [Fintype V] (G : SimpleGraph V)
    (S : Set V) (e : G.edgeSet) :
    e ∈ (G.inducedEdgeCoordFinset S) ↔ e.1.out.1 ∈ S ∧ e.1.out.2 ∈ S := by
  have hadj : G.Adj e.1.out.1 e.1.out.2 := by
    have he : s(e.1.out.1, e.1.out.2) ∈ G.edgeSet := by
      simp [e.1.out_eq]
    exact (SimpleGraph.mem_edgeSet (G := G) (v := e.1.out.1) (w := e.1.out.2)).1 he
  -- Rewrite induced-edge membership through the canonical endpoint presentation of `e`.
  rw [mem_inducedEdgeCoordFinset_iff, ← e.1.out_eq, SimpleGraph.Subgraph.mem_edgeSet]
  simp [SimpleGraph.Subgraph.induce, hadj]

variable {G : SimpleGraph V}

/-- The edges of a subgraph `H` correspond bijectively to the edges of
`G` that lie in `H`. -/
lemma Subgraph.card_edgeSet_subtype_eq [Fintype V] (H : G.Subgraph) :
    Fintype.card {e : G.edgeSet // e.1 ∈ H.edgeSet} = Fintype.card H.edgeSet := by
  classical
  refine Fintype.card_congr ?_
  refine
    { toFun := fun e ↦ ⟨e.1.1, e.2⟩
      invFun := fun e ↦ ⟨⟨e.1, H.edgeSet_subset e.2⟩, e.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro e
    cases e
    rfl
  · intro e
    cases e
    rfl

/-- The edge set of `T.induce S` is exactly the intersection of the
edges of `T` with the edges whose endpoints both lie in `S`. -/
lemma Subgraph.induce_edgeSet_eq_inter_induce_top (T : G.Subgraph) (S : Set V) :
    (T.induce S).edgeSet = T.edgeSet ∩ ((⊤ : G.Subgraph).induce S).edgeSet := by
  -- On each edge, membership means being an edge of `T` whose endpoints both lie in `S`.
  ext e
  induction e using Sym2.ind with
  | h u v =>
      simp only [SimpleGraph.Subgraph.mem_edgeSet, Set.mem_inter_iff, SimpleGraph.Subgraph.induce]
      constructor
      · rintro ⟨hu, hv, huv⟩
        exact ⟨huv, hu, hv, T.adj_sub huv⟩
      · rintro ⟨huv, hu, hv, _⟩
        exact ⟨hu, hv, huv⟩

/-- Summing a subgraph incidence vector over the ambient edges induced by a vertex subset of
a finite graph counts the induced edges of the subgraph. -/
lemma Subgraph.sum_edgeIncidenceVector_induced [Fintype V]
    (T : G.Subgraph) (S : Finset V) :
    Finset.sum (G.inducedEdgeCoordFinset (S : Set V)) (fun e ↦ T.edgeIncidenceVector ℝ e) =
      Fintype.card ((T.induce (S : Set V)).edgeSet) := by
  classical
  calc
    Finset.sum (G.inducedEdgeCoordFinset (S : Set V)) (fun e ↦ T.edgeIncidenceVector ℝ e)
        = ∑ e : G.edgeSet,
            if e.1 ∈ ((⊤ : G.Subgraph).induce (S : Set V)).edgeSet then
              T.edgeIncidenceVector ℝ e
            else 0 := by
              rw [SimpleGraph.inducedEdgeCoordFinset, Finset.sum_filter]
    _ = ∑ e : G.edgeSet, if e.1 ∈ (T.induce (S : Set V)).edgeSet then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro e he
          have hmem :
              e.1 ∈ (T.induce (S : Set V)).edgeSet ↔
                e.1 ∈ ((⊤ : G.Subgraph).induce (S : Set V)).edgeSet ∧ e.1 ∈ T.edgeSet := by
            rw [T.induce_edgeSet_eq_inter_induce_top (S : Set V)]
            simp [and_comm]
          by_cases hS : e.1 ∈ ((⊤ : G.Subgraph).induce (S : Set V)).edgeSet
          · by_cases hT : e.1 ∈ T.edgeSet
            · simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, hS, hT, hmem]
            · simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, hS, hT, hmem]
          · simp [hS, hmem]
    _ = Fintype.card ((T.induce (S : Set V)).edgeSet) := by
          simpa only [Subgraph.edgeIncidenceVector_apply] using
            (T.induce (S : Set V)).sum_edgeIncidenceVector

/-- A real subgraph incidence vector is coordinatewise nonnegative. -/
lemma Subgraph.edgeIncidenceVector_nonneg (T : G.Subgraph) :
    ∀ e : G.edgeSet, 0 ≤ T.edgeIncidenceVector ℝ e := by
  -- Each coordinate is either `0` or `1`.
  intro e
  by_cases h : e.1 ∈ T.edgeSet
  · simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, h]
  · simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, h]

/-- An edge of a finite graph is induced by the complement of a connected component exactly
when it is not induced by the component. -/
lemma ConnectedComponent.induced_compl_mem_iff_not_mem [Fintype V]
    (C : G.ConnectedComponent) {e : G.edgeSet} :
    e ∈ G.inducedEdgeCoordFinset (((Finset.univ \ C.supp.toFinset : Finset V) : Set V)) ↔
      e ∉ G.inducedEdgeCoordFinset (C.supp.toFinset : Set V) := by
  classical
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h u v =>
      have hadj : G.Adj u v := by
        simpa using he
      have hiff := C.mem_supp_congr_adj hadj
      by_cases hu : u ∈ C.supp
      · have hv : v ∈ C.supp := hiff.mp hu
        simp [SimpleGraph.inducedEdgeCoordFinset, hu, hv, hadj]
      · have hv : v ∉ C.supp := by
          intro hv
          exact hu (hiff.mpr hv)
        simp [SimpleGraph.inducedEdgeCoordFinset, hu, hv, hadj]

/-- A real subgraph incidence vector is the coordinatewise cast of an integer vector. -/
lemma Subgraph.edgeIncidenceVector_mem_integerRange (T : G.Subgraph) :
    T.edgeIncidenceVector ℝ ∈
      Set.range (fun z : G.edgeSet → ℤ ↦ Int.cast ∘ z) := by
  refine ⟨fun e ↦ if e.1 ∈ T.edgeSet then 1 else 0, ?_⟩
  -- Each incidence coordinate is exactly the cast of the corresponding `0/1` indicator.
  funext e
  by_cases he : e.1 ∈ T.edgeSet
  · simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, he]
  · simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, he]

end

end SimpleGraph
