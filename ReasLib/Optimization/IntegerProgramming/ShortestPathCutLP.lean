/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.CutWeight
public import ReasLib.Optimization.IntegerProgramming.MinimumSTCut

/-!
# Cut relaxation for the undirected shortest path problem

The feasible region uses edge variables in `[0, 1]` and requires the sum of the
variables crossing each cut separating `s` from `t` to be at least one. The module
also defines the set of values attained by the linear edge-weight objective on this
region.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.4.4.
-/

public section

namespace SimpleGraph.ShortestPathCutLP

universe u

variable {V : Type u}

section

variable (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The cut-constraint and box-constraint feasible region for the undirected shortest
`s,t`-path linear program on `G`. -/
def feasible (s t : V) (x : G.edgeSet → ℝ) : Prop :=
  (∀ S : Finset V, SimpleGraph.IsSTCutSide s t S → 1 ≤ SimpleGraph.cutEdgeSum G x S) ∧
    (∀ e : G.edgeSet, 0 ≤ x e) ∧
      ∀ e : G.edgeSet, x e ≤ 1

/-- Membership in `feasible G s t x` means that every `s,t`-cut side has cut sum at least `1`
and every edge coordinate lies in the interval `[0, 1]`. -/
theorem feasible_iff
    {s t : V} {x : G.edgeSet → ℝ} :
    feasible G s t x ↔
      (∀ S : Finset V, SimpleGraph.IsSTCutSide s t S → 1 ≤ SimpleGraph.cutEdgeSum G x S) ∧
        (∀ e : G.edgeSet, 0 ≤ x e) ∧
          ∀ e : G.edgeSet, x e ≤ 1 := by
  -- This theorem only exposes the conjunction stored in `feasible`.
  rfl

/-- The `s,t`-cut inequality extracted from `feasible G s t x`. -/
theorem feasible_cut_ge_one
    {s t : V} {x : G.edgeSet → ℝ} (hx : feasible G s t x)
    {S : Finset V} (hS : SimpleGraph.IsSTCutSide s t S) :
    1 ≤ SimpleGraph.cutEdgeSum G x S := by
  -- The first feasibility conjunct is exactly the family of cut inequalities.
  exact hx.1 S hS

/-- The nonnegativity constraint extracted from `feasible G s t x`. -/
theorem feasible_nonneg
    {s t : V} {x : G.edgeSet → ℝ} (hx : feasible G s t x) (e : G.edgeSet) :
    0 ≤ x e := by
  -- The second feasibility conjunct records coordinatewise nonnegativity.
  exact hx.2.1 e

/-- The upper box constraint extracted from `feasible G s t x`. -/
theorem feasible_le_one
    {s t : V} {x : G.edgeSet → ℝ} (hx : feasible G s t x) (e : G.edgeSet) :
    x e ≤ 1 := by
  -- The final feasibility conjunct records the upper box bound.
  exact hx.2.2 e

/-- `objectiveValues G s t w` is the set of objective values attained by feasible
solutions of the undirected shortest `s,t`-path cut formulation on `G`. -/
def objectiveValues (s t : V) (w : G.edgeSet → ℝ) : Set ℝ :=
  {r | ∃ x : G.edgeSet → ℝ, feasible G s t x ∧ SimpleGraph.MinimumSTCut.objective G w x = r}

/-- `objectiveValues G s t w` is definitionally the set of real numbers attained by feasible
edge assignments through the objective. -/
theorem objectiveValues_def
    (s t : V) (w : G.edgeSet → ℝ) :
    objectiveValues G s t w =
      {r | ∃ x : G.edgeSet → ℝ, feasible G s t x ∧ SimpleGraph.MinimumSTCut.objective G w x = r} := by
  -- This companion theorem exposes the defining set-builder of `objectiveValues`.
  rfl

/-- Membership in `objectiveValues G s t w` means that some feasible edge assignment attains the
objective value `r`. -/
theorem mem_objectiveValues_iff
    {s t : V} {w : G.edgeSet → ℝ} {r : ℝ} :
    r ∈ objectiveValues G s t w ↔
      ∃ x : G.edgeSet → ℝ, feasible G s t x ∧ SimpleGraph.MinimumSTCut.objective G w x = r := by
  -- Unfold `objectiveValues` and simplify set membership to the defining existential.
  simp [objectiveValues_def]

end

end SimpleGraph.ShortestPathCutLP
