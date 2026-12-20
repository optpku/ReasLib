/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import ReasLib.Combinatorics.SimpleGraph.Cuts
public import ReasLib.Combinatorics.SimpleGraph.IncidentFinset
public import ReasLib.Optimization.SymmetricTravelingSalesman

/-!
# The Dantzig–Fulkerson–Johnson formulation

The symmetric traveling salesman formulation uses binary edge variables.
The selected edges have degree two at each vertex and cross each nonempty
proper vertex cut at least twice. The objective sums the costs of the
selected edges, and the module describes the objective values attained by
feasible edge vectors.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 2.7.
-/

open scoped BigOperators

public section

noncomputable section

namespace SymmetricTravelingSalesmanProblem

universe u

variable {V : Type u} [Fintype V]

namespace DFJ

section Feasible

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (P : SymmetricTravelingSalesmanProblem V)

/-- The DFJ feasibility constraints on the edge variables `x` require degree `2` at every vertex,
all proper-cut subtour inequalities, and binary edge values. -/
@[expose] def feasible (x : P.graph.edgeSet → ℝ) : Prop :=
  (∀ v : V, (SimpleGraph.incidentEdgeFinset P.graph v).sum x = 2) ∧
    (∀ S : Finset V, SimpleGraph.IsProperCutSide S →
      2 ≤ (SimpleGraph.cutEdgeFinset P.graph (S : Set V)).sum x) ∧
      ∀ e : P.graph.edgeSet, x e = 0 ∨ x e = 1

/-- Membership in `feasible P x` is exactly the conjunction of the degree equations, proper-cut
subtour inequalities, and binary edge constraints. -/
theorem feasible_iff
    {x : P.graph.edgeSet → ℝ} :
    feasible P x ↔
      (∀ v : V, (SimpleGraph.incidentEdgeFinset P.graph v).sum x = 2) ∧
        (∀ S : Finset V, SimpleGraph.IsProperCutSide S →
          2 ≤ (SimpleGraph.cutEdgeFinset P.graph (S : Set V)).sum x) ∧
          ∀ e : P.graph.edgeSet, x e = 0 ∨ x e = 1 := by
  -- This is the defining conjunction, so unfolding the owner predicate closes the goal.
  rfl

/-- The degree equation extracted from `feasible P x`. -/
theorem feasible_degree_eq_two
    {x : P.graph.edgeSet → ℝ}
    (h_feasible : feasible P x)
    (v : V) :
    (SimpleGraph.incidentEdgeFinset P.graph v).sum x = 2 := by
  -- Project the vertex-degree component of the feasibility conjunction.
  exact h_feasible.1 v

/-- The proper-cut subtour inequality extracted from `feasible P x`. -/
theorem feasible_subtour_ge_two
    {x : P.graph.edgeSet → ℝ}
    (h_feasible : feasible P x)
    {S : Finset V}
    (hS : SimpleGraph.IsProperCutSide S) :
    2 ≤ (SimpleGraph.cutEdgeFinset P.graph (S : Set V)).sum x := by
  -- Project the cut-inequality component and apply it to the chosen proper cut.
  exact h_feasible.2.1 S hS

/-- The binary edge-variable condition extracted from `feasible P x`. -/
theorem feasible_binary
    {x : P.graph.edgeSet → ℝ}
    (h_feasible : feasible P x)
    (e : P.graph.edgeSet) :
    x e = 0 ∨ x e = 1 := by
  -- Project the integrality component of the feasibility conjunction.
  exact h_feasible.2.2 e

end Feasible

section Objective

variable {V : Type u} [Fintype V]
variable (P : SymmetricTravelingSalesmanProblem V)

/-- The edge coordinates of `P.graph`, regarded as a finset. -/
@[expose] def edgeCoordinateFinset : Finset P.graph.edgeSet :=
  @Finset.univ _ (@SimpleGraph.fintypeEdgeSet _ P.graph inferInstance (Classical.decRel _))

/-- Every edge coordinate lies in `edgeCoordinateFinset P`. -/
theorem mem_edgeCoordinateFinset
    {e : P.graph.edgeSet} :
    e ∈ edgeCoordinateFinset P := by
  classical
  simp [edgeCoordinateFinset]

/-- The DFJ objective is the total edge cost weighted by the edge variables `x`. -/
@[expose] def objective (x : P.graph.edgeSet → ℝ) : ℝ :=
  (edgeCoordinateFinset P).sum fun e ↦ P.cost e * x e

/-- The DFJ objective is the sum of `P.cost e * x e` over all edge coordinates. -/
theorem objective_def
    (x : P.graph.edgeSet → ℝ) :
    objective P x =
      (edgeCoordinateFinset P).sum fun e ↦ P.cost e * x e := by
  rfl

end Objective

section ObjectiveValues

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (P : SymmetricTravelingSalesmanProblem V)

/-- The attained objective values of the DFJ formulation on `P`. -/
@[expose] def objectiveValues : Set ℝ :=
  {r | ∃ x : P.graph.edgeSet → ℝ, feasible P x ∧ objective P x = r}

/-- Membership in `objectiveValues P` means that some DFJ-feasible edge vector attains `r`. -/
theorem mem_objectiveValues_iff
    {r : ℝ} :
    r ∈ objectiveValues P ↔
      ∃ x : P.graph.edgeSet → ℝ, feasible P x ∧ objective P x = r := by
  -- Membership unfolds directly to the existential specification stored in the set builder.
  rfl

end ObjectiveValues

end DFJ

end SymmetricTravelingSalesmanProblem

end
