module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Real.Basic
public import ReasLib.Combinatorics.SimpleGraph.Cuts
public import ReasLib.Combinatorics.SimpleGraph.CutWeight

open scoped BigOperators

public section

namespace SimpleGraph.MinimumSTCut

universe u

variable {V : Type u}

section CutObjectiveValues

variable (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The real weights attained by finite `s,t`-cut sides in `G` under edge weights `w`. -/
def cutObjectiveValues (s t : V) (w : G.edgeSet → ℝ) : Set ℝ :=
  {r | ∃ S : Finset V, SimpleGraph.IsSTCutSide s t S ∧ G.cutWeight w S = r}

/-- Membership in `cutObjectiveValues G s t w` is witnessed by an `s,t`-cut side of weight `r`. -/
theorem mem_cutObjectiveValues_iff
    {s t : V} {w : G.edgeSet → ℝ} {r : ℝ} :
    r ∈ cutObjectiveValues G s t w ↔
      ∃ S : Finset V, SimpleGraph.IsSTCutSide s t S ∧ G.cutWeight w S = r := by
  rfl

/-- Every `s,t`-cut side contributes its cut weight to `cutObjectiveValues G s t w`. -/
theorem cutWeight_mem_cutObjectiveValues
    {s t : V} (w : G.edgeSet → ℝ) {S : Finset V} (hS : SimpleGraph.IsSTCutSide s t S) :
    G.cutWeight w S ∈ cutObjectiveValues G s t w := by
  rw [mem_cutObjectiveValues_iff]
  exact ⟨S, hS, rfl⟩

end CutObjectiveValues

section

variable (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- The sum of edge variables `x` over the edges occurring in a graph path `p`. -/
noncomputable def pathEdgeSum (x : G.edgeSet → ℝ) {s t : V} (p : G.Path s t) : ℝ :=
  open scoped Classical in
    ∑ e : G.edgeSet, if e.1 ∈ (p : G.Walk s t).edgeSet then x e else 0

/-- `pathEdgeSum G x p` expands to the ambient edge sum filtered by path-edge membership. -/
theorem pathEdgeSum_def
    (x : G.edgeSet → ℝ) {s t : V} (p : G.Path s t) :
    pathEdgeSum G x p =
      (open scoped Classical in
        ∑ e : G.edgeSet, if e.1 ∈ (p : G.Walk s t).edgeSet then x e else 0) := by
  rfl

/-- The feasible region of binary edge assignments covering every `s,t`-path with weight at least one. -/
def feasible (s t : V) (x : G.edgeSet → ℝ) : Prop :=
  (∀ p : G.Path s t, 1 ≤ pathEdgeSum G x p) ∧
    ∀ e : G.edgeSet, x e = 0 ∨ x e = 1

/-- Feasibility consists of the path-cover inequalities and binary edge coordinates. -/
theorem feasible_iff
    {s t : V} {x : G.edgeSet → ℝ} :
    feasible G s t x ↔
      (∀ p : G.Path s t, 1 ≤ pathEdgeSum G x p) ∧
        ∀ e : G.edgeSet, x e = 0 ∨ x e = 1 := by
  rfl

/-- A feasible assignment has path-edge sum at least one on every `s,t`-path. -/
theorem feasible_path_ge_one
    {s t : V} {x : G.edgeSet → ℝ} (hx : feasible G s t x) (p : G.Path s t) :
    1 ≤ pathEdgeSum G x p := by
  rw [feasible_iff] at hx
  exact hx.1 p

/-- A feasible assignment is binary on every edge coordinate. -/
theorem feasible_binary
    {s t : V} {x : G.edgeSet → ℝ} (hx : feasible G s t x) (e : G.edgeSet) :
    x e = 0 ∨ x e = 1 := by
  rw [feasible_iff] at hx
  exact hx.2 e

/-- The weighted edge objective of a binary `s,t`-path-cover assignment. -/
def objective (w : G.edgeSet → ℝ) (x : G.edgeSet → ℝ) : ℝ :=
  ∑ e : G.edgeSet, w e * x e

/-- `objective G w x` expands to the finite weighted sum of edge coordinates. -/
theorem objective_def
    (w : G.edgeSet → ℝ) (x : G.edgeSet → ℝ) :
    objective G w x = ∑ e : G.edgeSet, w e * x e := by
  rfl

/-- The real objective values attained by feasible binary `s,t`-path-cover assignments. -/
def objectiveValues (s t : V) (w : G.edgeSet → ℝ) : Set ℝ :=
  {r | ∃ x : G.edgeSet → ℝ, feasible G s t x ∧ objective G w x = r}

/-- Membership in `objectiveValues G s t w` is witnessed by a feasible assignment attaining `r`. -/
theorem mem_objectiveValues_iff
    {s t : V} {w : G.edgeSet → ℝ} {r : ℝ} :
    r ∈ objectiveValues G s t w ↔
      ∃ x : G.edgeSet → ℝ, feasible G s t x ∧ objective G w x = r := by
  rfl

end

end SimpleGraph.MinimumSTCut

end
