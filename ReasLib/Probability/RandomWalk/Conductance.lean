/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Basic.ENNReal.Inv
public import ReasLib.Probability.TransitionMatrix

public import Mathlib.Combinatorics.SimpleGraph.Maps
/-!
# Conductances for weighted random walks

A weighted random walk has symmetric conductances and transitions obtained
by dividing each edge weight by the total conductance out of its starting
state. Stochasticity forces every total conductance to be finite and nonzero.

For a simple graph, the weights are one on adjacent pairs and zero elsewhere.
The module relates these weights to induced graphs and subgraphs and shows
that reindexing by a finite equivalence preserves total conductance.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open scoped ENNReal

noncomputable section

namespace ProbabilityTheory

universe u

variable {E : Type u}

/-- The total outgoing conductance of the weight family `C` at the state `x`. -/
@[expose] def conductance (C : E → E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ∑' y : E, C x y

/-- A stochastic transition matrix `p` describes a random walk with conductance weights `C`
when `C` is symmetric and each transition entry `p x y` is `C x y` divided by the total
outgoing conductance at `x`. Stochasticity and this normalization imply that each total
conductance is finite. -/
class IsRandomWalkWithWeights (p C : E → E → ℝ≥0∞) : Prop where
  /-- Every row of the transition matrix sums to one. -/
  isStochastic : IsStochasticMatrix p
  /-- The conductance weights are symmetric. -/
  symmetric : ∀ x y : E, C x y = C y x
  /-- The transition matrix is obtained by normalizing the conductances rowwise. -/
  transition_eq : ∀ x y : E, p x y = C x y / conductance C x

/-- A random walk with weights has a stochastic transition matrix. -/
theorem IsRandomWalkWithWeights.isStochasticMatrix
    {p C : E → E → ℝ≥0∞} (h : IsRandomWalkWithWeights p C) :
    IsStochasticMatrix p :=
  h.isStochastic

-- Proof sketch: if `conductance C x = ∞`, then `transition_eq` forces every entry in the `x`-row
-- of `p` to vanish, so its row sum is `0`, contradicting the stochasticity condition
-- `∑' y, p x y = 1`.
/-- In a random walk with weights, each total conductance is automatically finite. -/
theorem IsRandomWalkWithWeights.conductance_lt_top
    {p C : E → E → ℝ≥0∞} (h : IsRandomWalkWithWeights p C) (x : E) :
    conductance C x < ∞ := by
  rw [lt_top_iff_ne_top]
  intro hx
  have hp_zero : ∀ y : E, p x y = 0 := by
    intro y
    rw [h.transition_eq x y, hx, ENNReal.div_top]
  have hsum_zero : ∑' y : E, p x y = 0 := by
    simp [hp_zero]
  have hstochastic := h.isStochastic x
  rw [hsum_zero] at hstochastic
  simp at hstochastic

/-- In a weighted random walk, the total conductance at every state is nonzero. -/
theorem IsRandomWalkWithWeights.conductance_ne_zero
    {p C : E → E → ℝ≥0∞} (h : IsRandomWalkWithWeights p C) (x : E) :
    conductance C x ≠ 0 := by
  intro hx
  have hC_zero : ∀ y, C x y = 0 := ENNReal.tsum_eq_zero.mp hx
  have hp_zero (y : E) : p x y = 0 := by
    rw [h.transition_eq x y, hC_zero y, ENNReal.zero_div]
  have hrow := h.isStochastic x
  simp [hp_zero] at hrow

/-- The unit conductance family attached to a simple graph: adjacent vertices carry weight `1`,
and nonadjacent vertices carry weight `0`. -/
@[expose] noncomputable def simpleGraphWeights (G : SimpleGraph E) : E → E → ℝ≥0∞ :=
  fun x y ↦ @ite ℝ≥0∞ (G.Adj x y) (Classical.propDecidable (G.Adj x y)) 1 0

-- Proof sketch: use symmetry of adjacency in a simple graph to rewrite
-- `G.Adj x y ↔ G.Adj y x`, then both indicator-style cases coincide.
/-- The unit edge weights of a simple graph are symmetric. -/
theorem simpleGraphWeights_symmetric (G : SimpleGraph E) :
    ∀ x y : E, simpleGraphWeights G x y = simpleGraphWeights G y x := by
  intro x y
  -- Symmetry makes both indicators take the same branch.
  by_cases h : G.Adj x y
  · simp [simpleGraphWeights, h, (G.adj_comm x y).mp h]
  · have hrev : ¬ G.Adj y x := fun h' ↦ h ((G.adj_comm x y).mpr h')
    simp [simpleGraphWeights, h, hrev]

/-- A transition matrix `p` describes a simple random walk on `G` when its conductance
weights are the indicator of adjacency in `G`. -/
abbrev IsSimpleRandomWalk (p : E → E → ℝ≥0∞) (G : SimpleGraph E) : Prop :=
  IsRandomWalkWithWeights p (simpleGraphWeights G)

/-- The unit edge weights on an induced graph are exactly the ambient
unit edge weights evaluated on the underlying vertices. -/
theorem simpleGraphWeights_induce_apply
    {s : Set E} (G : SimpleGraph E) (y z : s) :
    simpleGraphWeights (SimpleGraph.induce s G) y z = simpleGraphWeights G y.1 z.1 := by
  -- Proof comment: induced adjacency is definitionally the ambient adjacency restricted to the
  -- subtype carrier.
  classical
  simp [simpleGraphWeights]

/-- Unit edge weights are pointwise monotone under passage to a simple subgraph. -/
theorem simpleGraphWeights_le_of_isSubgraph {V : Type u}
    (G H : SimpleGraph V) (hHG : H ≤ G) :
    ∀ x y : V, simpleGraphWeights H x y ≤ simpleGraphWeights G x y := by
  intro x y
  -- Proof comment: split on adjacency in the smaller graph `H`; if it is present, `hHG` moves it
  -- to `G`, and if it is absent the left-hand unit weight is already `0`.
  by_cases hxyH : H.Adj x y
  · have hxyG : G.Adj x y := hHG hxyH
    simp [simpleGraphWeights, hxyH, hxyG]
  · by_cases hxyG : G.Adj x y
    · simp [simpleGraphWeights, hxyH, hxyG]
    · simp [simpleGraphWeights, hxyH, hxyG]

/-- Reindexing a finite conductance family along an equivalence preserves
the row conductance at corresponding vertices. -/
theorem conductance_comp_equiv
    {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (D : β → β → ℝ≥0∞) (u : α) :
    conductance (fun a b ↦ D (e a) (e b)) u = conductance D (e u) := by
  -- Proof comment: the row sum is unchanged after reindexing the finite target type by `e`.
  unfold conductance
  rw [tsum_fintype, tsum_fintype]
  simpa using Equiv.sum_comp e (fun b : β ↦ D (e u) b)

end ProbabilityTheory
