/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Defs
public import ReasLib.Combinatorics.SimpleGraph.CliqueMatrix

/-!
# Stable-set covering for graph coloring

The maximal stable sets of a finite simple graph are the maximal cliques
of its complement. The covering formulation assigns one binary variable to
each maximal stable set and requires at least one selected set through every
vertex. Its objective counts the selected sets, and `objectiveValues`
collects the counts attained by feasible selections.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 2.14.
-/

public section

open scoped BigOperators

namespace SimpleGraph
namespace StableSetColoring

universe u

variable {V : Type u} [Fintype V]

/-- The finite family of all maximal stable sets of the finite graph `G`. -/
noncomputable def maximalStableSets (G : SimpleGraph V) : Finset (Finset V) :=
  Gᶜ.maximalCliques

/-- Membership in `maximalStableSets G` is equivalent to maximality of the corresponding
independent set in `G`. -/
theorem mem_maximalStableSets_iff
    (G : SimpleGraph V)
    (S : Finset V) :
    S ∈ maximalStableSets G ↔ Maximal G.IsIndepSet (S : Set V) := by
  simp only [maximalStableSets, SimpleGraph.mem_maximalCliques_iff,
    SimpleGraph.isMaximalClique_compl]

/-- The maximal stable sets of `G` that contain the chosen vertex `v`. -/
noncomputable def maximalStableSetsContaining
    (G : SimpleGraph V)
    (v : V) :
    Finset (maximalStableSets G) :=
  open scoped Classical in
    (maximalStableSets G).attach.filter fun S ↦ v ∈ (S : Finset V)

/-- Membership in `maximalStableSetsContaining G v` means that the indexed maximal stable set
contains `v`. -/
theorem mem_maximalStableSetsContaining_iff
    {G : SimpleGraph V}
    {v : V}
    {S : maximalStableSets G} :
    S ∈ maximalStableSetsContaining G v ↔ v ∈ (S : Finset V) := by
  classical
  simp only [maximalStableSetsContaining, Finset.mem_filter, Finset.mem_attach, true_and]

/-- The stable-set covering objective is the sum of integer variables indexed by maximal stable
sets. -/
noncomputable def objective
    {G : SimpleGraph V}
    (x : maximalStableSets G → ℤ) :
    ℤ :=
  ∑ S, x S

/-- Unfolding equation for the stable-set covering objective. -/
theorem objective_def
    {G : SimpleGraph V}
    (x : maximalStableSets G → ℤ) :
    objective x = ∑ S, x S := by
  rfl

/-- A stable-set covering solution is binary and covers every vertex with total weight at least
one among the maximal stable sets containing that vertex. -/
noncomputable def feasible
  (G : SimpleGraph V)
  (x : maximalStableSets G → ℤ) :
  Prop :=
  (∀ S : maximalStableSets G, x S = 0 ∨ x S = 1) ∧
    ∀ v : V, 1 ≤ Finset.sum (maximalStableSetsContaining G v) x

/-- Feasibility is equivalent to the binary variable and vertex-covering constraints. -/
theorem feasible_iff
    {G : SimpleGraph V}
    {x : maximalStableSets G → ℤ} :
    feasible G x ↔
      (∀ S : maximalStableSets G, x S = 0 ∨ x S = 1) ∧
        ∀ v : V, 1 ≤ Finset.sum (maximalStableSetsContaining G v) x := by
  rfl

/-- The set of objective values attained by feasible stable-set covering solutions on `G`. -/
noncomputable def objectiveValues
    (G : SimpleGraph V) :
    Set ℤ :=
  {r | ∃ x : maximalStableSets G → ℤ, feasible G x ∧ objective x = r}

/-- Membership in `objectiveValues G` means that a feasible solution attains the value `r`. -/
theorem mem_objectiveValues_iff
    {G : SimpleGraph V}
    {r : ℤ} :
    r ∈ objectiveValues G ↔
      ∃ x : maximalStableSets G → ℤ, feasible G x ∧ objective x = r := by
  rfl

end StableSetColoring
end SimpleGraph

end
