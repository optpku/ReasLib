/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Image
public import Mathlib.Order.Bounds.Defs

/-!
# The symmetric traveling salesman problem

The input is an undirected graph with real edge costs. The feasible closed
walks are Hamiltonian cycles, and a tour's cost is the sum of the costs of
its traversed edges. A least attained objective value exists at a given
cost exactly when an optimal tour witnesses that cost.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 2.7.
-/

public section

universe u

/-- The weighted undirected-graph data underlying a symmetric traveling salesman problem. -/
structure SymmetricTravelingSalesmanProblem (V : Type u) where
  graph : SimpleGraph V
  cost : graph.edgeSet → ℝ

namespace SymmetricTravelingSalesmanProblem

variable {V : Type u}

/-- Build a symmetric traveling salesman problem from an undirected graph and edge costs. -/
def ofGraph (graph : SimpleGraph V) (cost : graph.edgeSet → ℝ) :
    SymmetricTravelingSalesmanProblem V :=
  { graph := graph, cost := cost }

/-- A closed walk in the graph of `P`, recorded together with its start vertex. -/
structure ClosedWalk (P : SymmetricTravelingSalesmanProblem V) where
  start : V
  walk : P.graph.Walk start start

/-- Build a closed-walk datum from a closed walk in the graph of `P`. -/
def ClosedWalk.ofWalk (P : SymmetricTravelingSalesmanProblem V) {v : V}
    (walk : P.graph.Walk v v) : P.ClosedWalk :=
  { start := v, walk := walk }

/-- A Hamiltonian tour in `P` is a closed walk whose underlying walk is a Hamiltonian cycle. -/
def IsHamiltonianTour [DecidableEq V]
    (P : SymmetricTravelingSalesmanProblem V) (t : P.ClosedWalk) : Prop :=
  t.walk.IsHamiltonianCycle

/-- Membership in `P.IsHamiltonianTour t` is exactly the canonical Hamiltonian-cycle condition on `t.walk`. -/
theorem isHamiltonianTour_iff [DecidableEq V]
    {P : SymmetricTravelingSalesmanProblem V} {t : P.ClosedWalk} :
    P.IsHamiltonianTour t ↔ t.walk.IsHamiltonianCycle := by
  rfl

/-- The feasible tours of `P` are its Hamiltonian tours. -/
def feasibleSet [DecidableEq V] (P : SymmetricTravelingSalesmanProblem V) : Set P.ClosedWalk :=
  {t | P.IsHamiltonianTour t}

/-- Membership in `P.feasibleSet` means that the chosen closed walk is a Hamiltonian tour. -/
theorem mem_feasibleSet_iff [DecidableEq V]
    {P : SymmetricTravelingSalesmanProblem V} {t : P.ClosedWalk} :
    t ∈ P.feasibleSet ↔ P.IsHamiltonianTour t := by
  rfl

/-- The total cost of a closed walk is the sum of the costs of its traversed edges in order. -/
def objective (P : SymmetricTravelingSalesmanProblem V) (t : P.ClosedWalk) : ℝ :=
  (t.walk.edges.attach.map fun e ↦ P.cost ⟨e.1, t.walk.edges_subset_edgeSet e.2⟩).sum

/-- Unfolding equation for `P.objective`. -/
theorem objective_def
    (P : SymmetricTravelingSalesmanProblem V) (t : P.ClosedWalk) :
    P.objective t =
      (t.walk.edges.attach.map fun e ↦ P.cost ⟨e.1, t.walk.edges_subset_edgeSet e.2⟩).sum := by
  rfl

/-- The attained objective values of the symmetric traveling salesman problem `P`. -/
def objectiveValues [DecidableEq V] (P : SymmetricTravelingSalesmanProblem V) : Set ℝ :=
  P.objective '' P.feasibleSet

/-- Membership in `P.objectiveValues` means that some Hamiltonian tour attains the value `r`. -/
theorem mem_objectiveValues_iff [DecidableEq V]
    {P : SymmetricTravelingSalesmanProblem V} {r : ℝ} :
    r ∈ P.objectiveValues ↔
      ∃ t : P.ClosedWalk, P.IsHamiltonianTour t ∧ P.objective t = r := by
  simp [objectiveValues, feasibleSet]

/-- The least attained objective value is equivalent to an optimal Hamiltonian tour witness. -/
theorem isLeast_objectiveValues_iff [DecidableEq V]
    (P : SymmetricTravelingSalesmanProblem V) {r : ℝ} :
    IsLeast P.objectiveValues r ↔
      ∃ t : P.ClosedWalk, P.IsHamiltonianTour t ∧
        P.objective t = r ∧
          ∀ t' : P.ClosedWalk, P.IsHamiltonianTour t' → r ≤ P.objective t' := by
  constructor
  · rintro ⟨hr, hlb⟩
    rcases P.mem_objectiveValues_iff.1 hr with ⟨t, ht, hobj⟩
    refine ⟨t, ht, hobj, ?_⟩
    intro t' ht'
    exact hlb (P.mem_objectiveValues_iff.2 ⟨t', ht', rfl⟩)
  · rintro ⟨t, ht, hobj, hmin⟩
    refine ⟨P.mem_objectiveValues_iff.2 ⟨t, ht, hobj⟩, ?_⟩
    intro r' hr'
    rcases P.mem_objectiveValues_iff.1 hr' with ⟨t', ht', hobj'⟩
    rw [← hobj']
    exact hmin t' ht'

/-- The least attained objective value is equivalent to a feasible-set witness with a pointwise lower bound. -/
theorem isLeast_objectiveValues_iff_exists_mem_feasibleSet [DecidableEq V]
    (P : SymmetricTravelingSalesmanProblem V) {r : ℝ} :
    IsLeast P.objectiveValues r ↔
      ∃ t : P.ClosedWalk, t ∈ P.feasibleSet ∧
        P.objective t = r ∧
          ∀ t' : P.ClosedWalk, t' ∈ P.feasibleSet → r ≤ P.objective t' := by
  constructor
  · rintro h
    rcases P.isLeast_objectiveValues_iff.1 h with ⟨t, ht, hobj, hmin⟩
    refine ⟨t, (P.mem_feasibleSet_iff.2 ht), hobj, ?_⟩
    intro t' ht'
    exact hmin t' (P.mem_feasibleSet_iff.1 ht')
  · rintro ⟨t, ht, hobj, hmin⟩
    refine P.isLeast_objectiveValues_iff.2 ?_
    refine ⟨t, (P.mem_feasibleSet_iff.1 ht), hobj, ?_⟩
    intro t' ht'
    exact hmin t' (P.mem_feasibleSet_iff.2 ht')

end SymmetricTravelingSalesmanProblem
