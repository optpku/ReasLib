/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.NetworkFlow
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Image
public import Mathlib.Order.Bounds.Defs

/-!
# The asymmetric traveling salesman problem

The problem data specify directed arc endpoints and real arc costs.
A feasible tour is a simple directed circuit that visits every vertex,
and its objective is the sum of the costs of its arcs. The module also
defines the linear objective on real arc vectors and characterizes a
least attained tour cost by a tour that minimizes the objective over
the feasible set.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.7.
-/

public section

open scoped BigOperators

universe u w

/-- The weighted directed-network data underlying an asymmetric traveling salesman problem. -/
structure AsymmetricTravelingSalesmanProblem (V : Type u) (A : Type w) where
  tail : A → V
  head : A → V
  cost : A → ℝ

namespace AsymmetricTravelingSalesmanProblem

variable {V : Type u} {A : Type w}

/-- The digraph determined by the endpoint maps of `P`, forgetting arc labels and costs. -/
@[expose]
def toDigraph (P : AsymmetricTravelingSalesmanProblem V A) : Digraph V where
  Adj u v := ∃ a : A, P.tail a = u ∧ P.head a = v

/-- A directed Hamiltonian tour in `P` is a simple directed circuit whose incident-vertex set
contains every vertex. -/
structure IsHamiltonianTour (P : AsymmetricTravelingSalesmanProblem V A) (C : Finset A) : Prop
    extends NetworkFlow.IsSimpleCircuit P.tail P.head C where
  visits_all : ∀ v : V, v ∈ NetworkFlow.circuitVertexSet P.tail P.head C

/-- Build a Hamiltonian tour from a simple circuit together with the proof that every vertex is
incident to one of its arcs. -/
@[expose]
def ofIsSimpleCircuit
    {P : AsymmetricTravelingSalesmanProblem V A} {C : Finset A}
    (hC : NetworkFlow.IsSimpleCircuit P.tail P.head C)
    (h_visits_all : ∀ v : V, v ∈ NetworkFlow.circuitVertexSet P.tail P.head C) :
    P.IsHamiltonianTour C :=
  { toIsSimpleCircuit := hC
    visits_all := h_visits_all }

/-- Membership in `P.IsHamiltonianTour C` is exactly the conjunction of the simple-circuit
condition and the requirement that every vertex is visited. -/
theorem isHamiltonianTour_iff
    {P : AsymmetricTravelingSalesmanProblem V A} {C : Finset A} :
    P.IsHamiltonianTour C ↔
      NetworkFlow.IsSimpleCircuit P.tail P.head C ∧
        ∀ v : V, v ∈ NetworkFlow.circuitVertexSet P.tail P.head C := by
  constructor
  · intro hC
    exact ⟨hC.toIsSimpleCircuit, hC.visits_all⟩
  · rintro ⟨hC, h_visits_all⟩
    exact ⟨hC, h_visits_all⟩

/-- The feasible tours of `P` are the arc sets that form Hamiltonian tours. -/
@[expose]
def feasibleSet (P : AsymmetricTravelingSalesmanProblem V A) : Set (Finset A) :=
  {C | P.IsHamiltonianTour C}

/-- Membership in `P.feasibleSet` means that the chosen arc set is a Hamiltonian tour. -/
theorem mem_feasibleSet_iff
    {P : AsymmetricTravelingSalesmanProblem V A} {C : Finset A} :
    C ∈ P.feasibleSet ↔ P.IsHamiltonianTour C := by
  rfl

/-- The linear arc objective of `P` is its arc cost vector paired with the real arc
variables `x`. -/
@[expose]
def arcObjective [Fintype A]
    (P : AsymmetricTravelingSalesmanProblem V A) (x : A → ℝ) : ℝ :=
  dotProduct P.cost x

/-- The linear arc objective is the sum of the costs weighted by the corresponding arc
variables. -/
theorem arcObjective_def [Fintype A]
    (P : AsymmetricTravelingSalesmanProblem V A) (x : A → ℝ) :
    P.arcObjective x = ∑ a, P.cost a * x a := by
  rfl

/-- The total cost of the arc set `C` is the sum of the arc costs of `P` over `C`. -/
@[expose]
def objective (P : AsymmetricTravelingSalesmanProblem V A) (C : Finset A) : ℝ :=
  C.sum P.cost

/-- Unfolding equation for `P.objective`. -/
theorem objective_def
    (P : AsymmetricTravelingSalesmanProblem V A) (C : Finset A) :
    P.objective C = C.sum P.cost := by
  rfl

/-- The attained objective values of the asymmetric traveling salesman problem `P`. -/
@[expose]
def objectiveValues (P : AsymmetricTravelingSalesmanProblem V A) : Set ℝ :=
  P.objective '' P.feasibleSet

/-- Membership in `P.objectiveValues` means that some Hamiltonian tour attains the value `r`. -/
theorem mem_objectiveValues_iff
    {P : AsymmetricTravelingSalesmanProblem V A} {r : ℝ} :
    r ∈ P.objectiveValues ↔
      ∃ C : Finset A, P.IsHamiltonianTour C ∧ P.objective C = r := by
  constructor
  · rintro ⟨C, hC, rfl⟩
    exact ⟨C, (mem_feasibleSet_iff.mp hC), rfl⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨C, (mem_feasibleSet_iff.mpr hC), rfl⟩

variable (P : AsymmetricTravelingSalesmanProblem V A)

/-- A real number is a least attained objective value of `P` exactly when a Hamiltonian tour
attains it and every Hamiltonian tour has at least that cost. -/
theorem isLeast_objectiveValues_iff
    {r : ℝ} :
    IsLeast P.objectiveValues r ↔
      ∃ C : Finset A, P.IsHamiltonianTour C ∧
        P.objective C = r ∧
          ∀ C' : Finset A, P.IsHamiltonianTour C' → r ≤ P.objective C' := by
  constructor
  · intro hr
    rcases hr with ⟨hr_mem, hr_lower⟩
    -- Convert least-value membership into a Hamiltonian-tour witness attaining `r`.
    rcases (P.mem_objectiveValues_iff.mp hr_mem) with ⟨C, hC, hObj⟩
    -- Re-express the lower-bound clause pointwise on Hamiltonian tours.
    have hr_lower' : ∀ ⦃r' : ℝ⦄, r' ∈ P.objectiveValues → r ≤ r' := by
      simpa [lowerBounds] using hr_lower
    refine ⟨C, hC, hObj, ?_⟩
    intro C' hC'
    have hmem : P.objective C' ∈ P.objectiveValues := by
      exact P.mem_objectiveValues_iff.mpr ⟨C', hC', rfl⟩
    exact hr_lower' hmem
  · rintro ⟨C, hC, hObj, hOpt⟩
    refine ⟨?_, ?_⟩
    -- Package the chosen optimal tour back into the attained-value set.
    · exact P.mem_objectiveValues_iff.mpr ⟨C, hC, hObj⟩
    -- Every attained value comes from some Hamiltonian tour.
    -- The tourwise optimum therefore yields the needed lower bound.
    · have hLower : ∀ ⦃r' : ℝ⦄, r' ∈ P.objectiveValues → r ≤ r' := by
        intro r' hr'
        rcases (P.mem_objectiveValues_iff.mp hr') with ⟨C', hC', hObj'⟩
        have hOpt' : r ≤ P.objective C' := hOpt C' hC'
        simpa [hObj'] using hOpt'
      simpa [lowerBounds] using hLower

/-- A real number is a least attained objective value of `P` exactly when a feasible tour
attains it and every feasible tour has at least that cost. -/
theorem isLeast_objectiveValues_iff_exists_mem_feasibleSet
    {r : ℝ} :
    IsLeast P.objectiveValues r ↔
      ∃ C : Finset A, C ∈ P.feasibleSet ∧
        P.objective C = r ∧
          ∀ C' : Finset A, C' ∈ P.feasibleSet → r ≤ P.objective C' := by
  constructor
  · intro hr
    rcases P.isLeast_objectiveValues_iff.mp hr with ⟨C, hC, hObj, hOpt⟩
    refine ⟨C, P.mem_feasibleSet_iff.mpr hC, hObj, ?_⟩
    intro C' hC'
    exact hOpt C' (P.mem_feasibleSet_iff.mp hC')
  · rintro ⟨C, hC, hObj, hOpt⟩
    refine P.isLeast_objectiveValues_iff.mpr ?_
    refine ⟨C, P.mem_feasibleSet_iff.mp hC, hObj, ?_⟩
    intro C' hC'
    exact hOpt C' (P.mem_feasibleSet_iff.mpr hC')


end AsymmetricTravelingSalesmanProblem
