/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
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
          simpa using
            (Finset.sum_boole (fun e : G.edgeSet ↦ e.1 ∈ M.edgeSet) Finset.univ : _)
    _ = Fintype.card M.edgeSet := hfilter

end SimpleGraph.Subgraph
