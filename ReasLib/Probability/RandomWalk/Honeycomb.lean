/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import ReasLib.Probability.RandomWalk.ConductanceKernel
public import ReasLib.Probability.RandomWalk.Voltage
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simple random walk on two hexagons

The graph consists of two hexagons sharing an edge. Unit conductances give the simple
random walk, whose kernel is irreducible because the graph is connected.

For the distinguished start vertex, the probability of hitting `one` before `zero`
is `8 / 17`. This is the value at the start of the electrical potential with
boundary values one and zero at the respective vertices.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

namespace ProbabilityTheory.Honeycomb

/-- The ten vertices of two hexagons sharing an edge, with distinguished vertices
`one`, `zero`, and `start`. -/
inductive Vertex
  | one
  | leftUpper
  | sharedUpper
  | start
  | lowerMiddle
  | leftLower
  | rightUpperLeft
  | rightUpperRight
  | zero
  | rightLower
  deriving DecidableEq, Nonempty

open Vertex

instance instFintypeVertex : Fintype Vertex :=
  ⟨{Vertex.one, leftUpper, sharedUpper, start, lowerMiddle,
      leftLower, rightUpperLeft, rightUpperRight, zero, rightLower}, fun v ↦ by cases v <;> simp⟩

/-- The finite honeycomb state space carries the discrete measurable structure. -/
instance instMeasurableSpaceVertex : MeasurableSpace Vertex := ⊤

/-- The measurable structure on the honeycomb state space is discrete. -/
instance instDiscreteMeasurableSpaceVertex : DiscreteMeasurableSpace Vertex := by
  infer_instance

/-- The undirected edges of the two-hexagon honeycomb graph, listed once each. -/
private def edges : Finset (Vertex × Vertex) :=
  { (one, leftUpper),
    (one, leftLower),
    (leftUpper, sharedUpper),
    (sharedUpper, start),
    (sharedUpper, rightUpperLeft),
    (start, lowerMiddle),
    (start, rightLower),
    (lowerMiddle, leftLower),
    (rightUpperLeft, rightUpperRight),
    (rightUpperRight, zero),
    (zero, rightLower) }

/-- The adjacency relation of the two-hexagon honeycomb graph. -/
private def adj (x y : Vertex) : Prop :=
  (x, y) ∈ edges ∨ (y, x) ∈ edges

private theorem adj_symm : Std.Symm adj := by
  constructor
  intro x y hxy
  simpa [adj, or_comm] using hxy

private theorem adj_irrefl : Std.Irrefl adj := by
  exact ⟨fun x ↦ by
    cases x <;> simp [adj, edges]⟩

/-- The honeycomb graph of two hexagons glued along the edge from `sharedUpper` to `start`. -/
def graph : SimpleGraph Vertex where
  Adj := adj
  symm := adj_symm
  loopless := adj_irrefl

/-- The unit conductance family of the honeycomb graph. -/
@[expose] def weights : Vertex → Vertex → ℝ≥0∞ :=
  simpleGraphWeights graph

/-- Summing over `Vertex` expands into the ten explicit
vertices of the honeycomb graph. -/
private lemma sum_vertex {α : Type*} [AddCommMonoid α] (f : Vertex → α) :
    ∑ y : Vertex, f y =
      f Vertex.one + f leftUpper + f sharedUpper + f start + f lowerMiddle +
        f leftLower + f rightUpperLeft + f rightUpperRight + f zero + f rightLower := by
  rw [show (Finset.univ : Finset Vertex) =
      { Vertex.one, leftUpper, sharedUpper, start, lowerMiddle, leftLower,
        rightUpperLeft, rightUpperRight, zero, rightLower } from rfl]
  simp [add_assoc]

/-- The simple random-walk transition matrix on the honeycomb graph. -/
@[expose] def transitionMatrix : Vertex → Vertex → ℝ≥0∞ :=
  conductanceTransitionMatrix weights

/-- The total conductance at each honeycomb vertex is its graph
degree, namely `3` at `sharedUpper` and `start`, and `2` elsewhere. -/
theorem conductance_eq (x : Vertex) :
    conductance weights x =
      if x = sharedUpper ∨ x = start then 3 else 2 := by
  -- Proof comment: this is a finite row sum of unit edge weights, so enumerating the ten
  -- vertices leaves exactly the graph degree of `x`.
  rw [conductance, tsum_fintype, sum_vertex]
  cases x <;> simp [weights, simpleGraphWeights, graph, adj, edges] <;> norm_num

-- Proof sketch: each honeycomb vertex has degree `2` or `3`, so the normalized unit-conductance
-- walk on `graph` is exactly the simple random walk on that graph.
/-- The normalized unit conductances give the simple random walk on the honeycomb graph. -/
instance isSimpleRandomWalk :
    IsSimpleRandomWalk transitionMatrix graph := by
  -- Proof comment: the walk is exactly the unit-conductance random walk once the row sums are
  -- identified with the vertex degrees from `conductance_eq`.
  refine conductanceTransitionMatrix_isRandomWalkWithWeights ?_ ?_ ?_
  · simpa [weights] using simpleGraphWeights_symmetric graph
  · intro x
    rw [conductance_eq]
    split_ifs <;> simp
  · intro x
    rw [conductance_eq]
    split_ifs <;> simp

/-- The honeycomb transition matrix is stochastic. -/
theorem isStochastic :
    IsStochasticMatrix transitionMatrix :=
  IsRandomWalkWithWeights.isStochasticMatrix isSimpleRandomWalk

/-- The discrete kernel associated with `transitionMatrix` is Markov. -/
instance instIsMarkovKernel : IsMarkovKernel (discreteMatrixKernel transitionMatrix) :=
  discreteMatrixKernel_isMarkovKernel _ isStochastic

/-- The absorbing boundary for the first-hit problem is
`{one, zero}`. -/
private def boundary : Set Vertex :=
  ({Vertex.one, zero} : Set Vertex)

/-- The explicit unit-boundary voltage on the honeycomb graph, with
value `1` at `one`, value `0` at `zero`, and the harmonic interpolation values on the interior
vertices. -/
private def voltage : Vertex → ℝ
  | Vertex.one => 1
  | leftUpper => 13 / 17
  | sharedUpper => 9 / 17
  | start => 8 / 17
  | lowerMiddle => 11 / 17
  | leftLower => 14 / 17
  | rightUpperLeft => 6 / 17
  | rightUpperRight => 3 / 17
  | zero => 0
  | rightLower => 4 / 17

/-- The explicit honeycomb voltage satisfies Kirchhoff's law off the
boundary `{one, zero}`. -/
private theorem voltage_isElectricalPotential :
    IsElectricalPotential weights boundary voltage := by
  refine
    { antisymm := ?_
      netFlowAt_eq_zero := ?_ }
  · intro x y
    rw [electricalCurrent_apply, electricalCurrent_apply, weights,
      simpleGraphWeights_symmetric graph x y]
    ring
  · intro x hx
    cases x with
    | one =>
        exact False.elim (hx (by simp [boundary]))
    | leftUpper =>
        rw [netFlowAt, sum_vertex]
        simp [electricalCurrent_apply, weights, voltage, graph,
          adj, edges, simpleGraphWeights]
        norm_num
    | sharedUpper =>
        rw [netFlowAt, sum_vertex]
        simp [electricalCurrent_apply, weights, voltage, graph,
          adj, edges, simpleGraphWeights]
        norm_num
    | start =>
        rw [netFlowAt, sum_vertex]
        simp [electricalCurrent_apply, weights, voltage, graph,
          adj, edges, simpleGraphWeights]
        norm_num
    | lowerMiddle =>
        rw [netFlowAt, sum_vertex]
        simp [electricalCurrent_apply, weights, voltage, graph,
          adj, edges, simpleGraphWeights]
        norm_num
    | leftLower =>
        rw [netFlowAt, sum_vertex]
        simp [electricalCurrent_apply, weights, voltage, graph,
          adj, edges, simpleGraphWeights]
        norm_num
    | rightUpperLeft =>
        rw [netFlowAt, sum_vertex]
        simp [electricalCurrent_apply, weights, voltage, graph,
          adj, edges, simpleGraphWeights]
        norm_num
    | rightUpperRight =>
        rw [netFlowAt, sum_vertex]
        simp [electricalCurrent_apply, weights, voltage, graph,
          adj, edges, simpleGraphWeights]
        norm_num
    | zero =>
        exact False.elim (hx (by simp [boundary]))
    | rightLower =>
        rw [netFlowAt, sum_vertex]
        simp [electricalCurrent_apply, weights, voltage, graph,
          adj, edges, simpleGraphWeights]
        norm_num

/-- The explicit honeycomb voltage matches the boundary datum
`1` at `one` and `0` at `zero`. -/
private theorem voltage_eqOn_boundary :
    Set.EqOn voltage
      (fun z : Vertex ↦ @ite ℝ (z = Vertex.one) (Classical.propDecidable _) 1 0)
      boundary := by
  intro z hz
  have hz' : z = Vertex.one ∨ z = zero := by
    simpa [boundary, Set.mem_insert_iff, Set.mem_singleton_iff] using hz
  rcases hz' with rfl | rfl
  · simp [voltage]
  · simp [voltage]

/-- Every honeycomb vertex is connected to `start` in the honeycomb
graph. -/
private theorem reachable_start (x : Vertex) :
    graph.Reachable x start := by
  cases x with
  | one =>
      exact
        (show graph.Adj one leftUpper by
          simp [graph, adj, edges]).reachable.trans <|
        (show graph.Adj leftUpper sharedUpper by
          simp [graph, adj, edges]).reachable.trans <|
        (show graph.Adj sharedUpper start by
          simp [graph, adj, edges]).reachable
  | leftUpper =>
      exact
        (show graph.Adj leftUpper sharedUpper by
          simp [graph, adj, edges]).reachable.trans <|
        (show graph.Adj sharedUpper start by
          simp [graph, adj, edges]).reachable
  | sharedUpper =>
      exact
        (show graph.Adj sharedUpper start by
          simp [graph, adj, edges]).reachable
  | start =>
      simp
  | lowerMiddle =>
      exact
        (show graph.Adj lowerMiddle start by
          simp [graph, adj, edges]).reachable
  | leftLower =>
      exact
        (show graph.Adj leftLower lowerMiddle by
          simp [graph, adj, edges]).reachable.trans <|
        (show graph.Adj lowerMiddle start by
          simp [graph, adj, edges]).reachable
  | rightUpperLeft =>
      exact
        (show graph.Adj rightUpperLeft sharedUpper by
          simp [graph, adj, edges]).reachable.trans <|
        (show graph.Adj sharedUpper start by
          simp [graph, adj, edges]).reachable
  | rightUpperRight =>
      exact
        (show graph.Adj rightUpperRight rightUpperLeft by
          simp [graph, adj, edges]).reachable.trans <|
        (show graph.Adj rightUpperLeft sharedUpper by
          simp [graph, adj, edges]).reachable.trans <|
        (show graph.Adj sharedUpper start by
          simp [graph, adj, edges]).reachable
  | zero =>
      exact
        (show graph.Adj zero rightLower by
          simp [graph, adj, edges]).reachable.trans <|
        (show graph.Adj rightLower start by
          simp [graph, adj, edges]).reachable
  | rightLower =>
      exact
        (show graph.Adj rightLower start by
          simp [graph, adj, edges]).reachable

/-- The honeycomb graph is connected. -/
private theorem preconnected : graph.Preconnected :=
  fun x y ↦ (reachable_start x).trans (reachable_start y).symm

/-- The honeycomb simple random walk kernel is irreducible with respect to counting measure. -/
instance instIsIrreducible :
    Kernel.IsIrreducible (Measure.count : Measure Vertex) (discreteMatrixKernel transitionMatrix) :=
  isSimpleRandomWalk.isIrreducible_of_preconnected preconnected

universe u

/-- For any Markov realization of the honeycomb simple random walk, the probability from
`start` of visiting `one` before `zero` is `8 / 17`. -/
theorem start_hit_one_before_zero
    {Ω : Type u} [MeasurableSpace Ω] {P : Vertex → ProbabilityMeasure Ω}
    {X : ℕ → Ω → Vertex}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n) P X] :
    F_A P X ({zero} : Set Vertex) start Vertex.one = (8 : ℝ) / 17 := by
  have hPotential :
      IsElectricalPotential weights ({zero, Vertex.one} : Set Vertex)
        voltage := by
    simpa [boundary, Set.pair_comm] using voltage_isElectricalPotential
  have hVoltageEq :
      voltage start =
        F_A P X ({zero} : Set Vertex) start Vertex.one := by
    -- Proof comment: this is the generic finite-network voltage formula specialized to the
    -- honeycomb graph and the boundary `{zero, one}`.
    exact
      ProbabilityTheory.voltage_eq_probability_hit_one_before_zero
        (p := transitionMatrix) (C := weights)
        (hWalk := isSimpleRandomWalk)
        (P := P) (X := X) (u := voltage)
        (zeroVertex := zero) (oneVertex := Vertex.one) (x := start)
        hPotential
        (by simpa only [boundary, Set.pair_comm] using voltage_eqOn_boundary)
  simpa [voltage] using hVoltageEq.symm

end ProbabilityTheory.Honeycomb
