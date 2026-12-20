/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.NetworkFlow.STFlow
public import ReasLib.LinearAlgebra.Matrix.DirectedIncidence
public import ReasLib.Optimization.LinearProgramming.StandardFormBasis
-- The pointwise incidence formula is used in the private matrix calculations.
import all ReasLib.LinearAlgebra.Matrix.DirectedIncidence
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The shortest-path linear program

A nonnegative unit flow from source to sink is represented in standard equality
form by the directed incidence matrix. In the absence of negative-length
directed circuits, every feasible flow has cost at least the length of some
simple source-to-sink path, and a feasible program attains its optimum.
A negative-length circuit makes a feasible program unbounded below.
Every basic optimal solution is the arc indicator of a shortest simple path.
-/

public section

open scoped BigOperators Matrix

universe u v

/-- The shortest-path linear program attached to a directed network, a source `s`, a sink `t`,
and an arc-length function. -/
structure ShortestPathLinearProgram (V : Type u) (A : Type v) where
  tail : A → V
  head : A → V
  s : V
  t : V
  length : A → ℝ

namespace ShortestPathLinearProgram

/-- The vertex list visited by an arc list `p` when it starts at `u`. -/
@[expose]
def walkVerticesFrom (P : ShortestPathLinearProgram V A) : V → List A → List V
  | u, [] => [u]
  | u, a :: p => u :: P.walkVerticesFrom (P.head a) p

/-- `IsDirectedWalkFromTo P u v p` means that the arc list `p` forms a directed walk from `u` to
`v` in the network underlying `P`. -/
@[expose]
def IsDirectedWalkFromTo (P : ShortestPathLinearProgram V A) : V → V → List A → Prop
  | u, v, [] => u = v
  | u, v, a :: p =>
      P.tail a = u ∧ P.IsDirectedWalkFromTo (P.head a) v p

/-- An `s,t`-walk in `P` is a directed walk from the source `s` to the sink `t`. -/
@[expose]
def IsStWalk (P : ShortestPathLinearProgram V A) (p : List A) : Prop :=
  P.IsDirectedWalkFromTo P.s P.t p

/-- An `s,t`-path in `P` is an `s,t`-walk with no repeated vertices. -/
@[expose]
def IsStPath (P : ShortestPathLinearProgram V A) (p : List A) : Prop :=
  P.IsStWalk p ∧ (P.walkVerticesFrom P.s p).Nodup

/-- The length of an arc list is the sum of the lengths of its arcs. -/
@[expose]
def pathLength (P : ShortestPathLinearProgram V A) (p : List A) : ℝ :=
  (p.map P.length).sum

/-- A directed circuit in `P` is a nonempty closed directed walk with no repeated vertices away
from its basepoint. -/
@[expose]
def IsCircuit (P : ShortestPathLinearProgram V A) (c : List A) : Prop :=
  c ≠ [] ∧ ∃ w, P.IsDirectedWalkFromTo w w c ∧ (P.walkVerticesFrom w c).tail.Nodup

/-- `P` contains a negative-length circuit when some directed circuit has negative total length. -/
@[expose]
def HasNegativeLengthCircuit (P : ShortestPathLinearProgram V A) : Prop :=
  ∃ c, P.IsCircuit c ∧ P.pathLength c < 0

/-- `P` has no negative-length circuit when every directed circuit has nonnegative total length. -/
@[expose]
def HasNoNegativeLengthCircuit (P : ShortestPathLinearProgram V A) : Prop :=
  ∀ c, P.IsCircuit c → 0 ≤ P.pathLength c

/-- An `s,t`-path is shortest when it minimizes total length among all `s,t`-paths in `P`. -/
@[expose]
def IsShortestStPath (P : ShortestPathLinearProgram V A) (p : List A) : Prop :=
  P.IsStPath p ∧ ∀ q, P.IsStPath q → P.pathLength p ≤ P.pathLength q

end ShortestPathLinearProgram

section ShortestPathLP

variable {V : Type} {A : Type}

namespace ShortestPathLinearProgram

/-- An arc vector is the characteristic vector of a shortest `s,t`-path when it indicates
exactly the arcs of some shortest `s,t`-path. -/
@[expose]
def IsCharacteristicVectorOfShortestStPath
    (P : ShortestPathLinearProgram V A) (x : A → ℝ) : Prop :=
  let _ : DecidableEq A := Classical.decEq A
  ∃ p : List A, P.IsShortestStPath p ∧ x = NetworkFlow.circuitCharacteristicVector p.toFinset

section Flow

variable [Fintype A]

/-- The right-hand side of the source-sink balance at `v` is the source indicator minus
the sink indicator. -/
@[expose]
noncomputable def balanceRhs (P : ShortestPathLinearProgram V A) (v : V) : ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  (if v = P.s then 1 else 0) - (if v = P.t then 1 else 0)

/-- A feasible arc vector is a nonnegative `s,t`-flow of value one, with flow conserved
away from the source and sink. -/
@[expose]
def IsFeasible (P : ShortestPathLinearProgram V A) (x : A → ℝ) : Prop :=
  NetworkFlow.IsSTFlow P.tail P.head P.s P.t x ∧
    NetworkFlow.stFlowValue P.tail P.head P.s x = 1

/-- A feasible unit flow has distinct source and sink. -/
theorem IsFeasible.source_ne_sink
    {P : ShortestPathLinearProgram V A} {x : A → ℝ} (hx : P.IsFeasible x) :
    P.s ≠ P.t := by
  intro hst
  rcases hx with ⟨hxflow, hxvalue⟩
  have hbalance := NetworkFlow.stFlowValue_eq_sinkBalance hxflow
  have hbalance' :
      NetworkFlow.stFlowValue P.tail P.head P.s x =
        NetworkFlow.incoming P.head x P.s - NetworkFlow.outgoing P.tail x P.s := by
    simpa [hst] using hbalance
  have hzero : NetworkFlow.stFlowValue P.tail P.head P.s x = 0 := by
    have hsource :
        NetworkFlow.outgoing P.tail x P.s = NetworkFlow.incoming P.head x P.s := by
      unfold NetworkFlow.stFlowValue at hbalance'
      linarith
    rw [NetworkFlow.stFlowValue]
    exact sub_eq_zero.mpr hsource
  have h10 : (1 : ℝ) = 0 := by
    rw [← hxvalue, hzero]
  norm_num at h10

/-- The `Fin`-indexed coordinate vector obtained by reindexing an arc vector along the canonical
enumeration of `A`. -/
@[expose]
noncomputable def arcCoordinates (x : A → ℝ) :
    Fin (Fintype.card A) → ℝ :=
  fun j ↦ x ((Fintype.equivFin A).symm j)

section Basic

variable [Fintype V]

/-- The digraph underlying `P` has an adjacency for each pair of vertices joined by an
arc in the given direction. -/
@[expose]
def digraph (P : ShortestPathLinearProgram V A) : Digraph V where
  Adj u v := ∃ a, P.tail a = u ∧ P.head a = v

/-- The `Fin`-indexed right-hand side vector obtained from `P.balanceRhs` by reindexing the
vertices along the canonical enumeration of `V`. -/
@[expose]
noncomputable def balanceCoordinates (P : ShortestPathLinearProgram V A) :
    Fin (Fintype.card V) → ℝ :=
  fun i ↦ P.balanceRhs ((Fintype.equivFin V).symm i)

/-- The head-minus-tail node-arc incidence matrix of `P`, reindexed along the canonical
`Fintype.equivFin` enumerations of the vertices and arcs. -/
noncomputable abbrev incidenceMatrix (P : ShortestPathLinearProgram V A) :
    Matrix (Fin (Fintype.card V)) (Fin (Fintype.card A)) ℝ :=
  let M : Matrix V A ℝ :=
    digraph_incidence_matrix ℝ P.tail P.head
  Matrix.reindex (Fintype.equivFin V) (Fintype.equivFin A) M

/-- Multiplying the unreindexed incidence matrix by an arc vector records
incoming minus outgoing flow at each vertex. -/
private theorem digraph_incidence_matrix_mulVec_apply
    (tail head : A → V) (x : A → ℝ) (v : V) :
    (digraph_incidence_matrix ℝ tail head *ᵥ x) v =
      NetworkFlow.incoming head x v - NetworkFlow.outgoing tail x v := by
  classical
  have hhead_sum :
      ∑ e, (if v = head e then x e else 0) = NetworkFlow.incoming head x v := by
    -- The head-indicator summand keeps exactly the arcs entering `v`.
    rw [NetworkFlow.incoming_def]
    rw [NetworkFlow.incomingArcs, Finset.sum_filter]
    simp [eq_comm]
  have htail_sum :
      ∑ e, (if v = tail e then x e else 0) = NetworkFlow.outgoing tail x v := by
    -- The tail-indicator summand keeps exactly the arcs leaving `v`.
    rw [NetworkFlow.outgoing_def]
    rw [NetworkFlow.outgoingArcs, Finset.sum_filter]
    simp [eq_comm]
  -- Splitting the incidence entry into head and tail parts exposes the vertex balance formula.
  calc
    (digraph_incidence_matrix ℝ tail head *ᵥ x) v
        = ∑ e, (((if v = head e then (1 : ℝ) else 0) -
            (if v = tail e then 1 else 0)) * x e) := by
            simp [Matrix.mulVec, dotProduct, digraph_incidence_matrix]
    _ = ∑ e, ((if v = head e then x e else 0) -
          (if v = tail e then x e else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro e he
            by_cases hhead : v = head e
            · by_cases htail : v = tail e
              · have hend : head e = tail e := hhead.symm.trans htail
                simp [hhead, hend]
              · have hend : head e ≠ tail e := fun hend ↦ htail (hhead.trans hend)
                simp [hhead, hend]
            · by_cases htail : v = tail e
              · have hend : tail e ≠ head e := fun hend ↦ hhead (htail.trans hend)
                simp [htail, hend]
              · simp [hhead, htail]
    _ = (∑ e, (if v = head e then x e else 0)) -
          ∑ e, (if v = tail e then x e else 0) := by
            rw [Finset.sum_sub_distrib]
    _ = NetworkFlow.incoming head x v - NetworkFlow.outgoing tail x v := by
          rw [hhead_sum, htail_sum]

/-- Reindexing a finite matrix to canonical `Fin` index types commutes with
matrix-vector multiplication after composing the vector with the column equivalence. -/
private theorem reindexed_mulVec_apply
    {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ)
    (eα : α ≃ Fin (Fintype.card α))
    (eβ : β ≃ Fin (Fintype.card β))
    (x : Fin (Fintype.card β) → ℝ) :
    Matrix.reindex eα eβ M *ᵥ x =
      fun i ↦ (M *ᵥ ((LinearEquiv.funCongrLeft ℝ ℝ eβ) x)) (eα.symm i) := by
  have hlin :=
    congrArg
      (fun T :
          (Fin (Fintype.card β) → ℝ) →ₗ[ℝ]
            Fin (Fintype.card α) → ℝ ↦
        T x)
      (Matrix.mulVecLin_reindex (R := ℝ) eα eβ M)
  -- Evaluating the canonical reindexing linear equivalence gives the required formula.
  exact funext (fun i => congrFun hlin i)

/-- The reindexed incidence matrix applied to the reindexed arc vector is
the same vertex-balance vector as in the original arc coordinates. -/
private theorem incidenceMatrix_mulVec_arcCoordinates_apply
    (P : ShortestPathLinearProgram V A) (x : A → ℝ) (i : Fin (Fintype.card V)) :
    (P.incidenceMatrix *ᵥ arcCoordinates x) i =
      NetworkFlow.incoming P.head x ((Fintype.equivFin V).symm i) -
        NetworkFlow.outgoing P.tail x ((Fintype.equivFin V).symm i) := by
  let M : Matrix V A ℝ := digraph_incidence_matrix ℝ P.tail P.head
  have hcoords :
      (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin A)) (arcCoordinates x) = x := by
    -- The canonical arc-coordinate reindexing is definitionally inverse to evaluation on `A`.
    ext a
    simp [arcCoordinates]
  have hmul :=
    congrFun
      (reindexed_mulVec_apply M (Fintype.equivFin V) (Fintype.equivFin A) (arcCoordinates x))
      i
  -- After undoing the coordinate change, the unreindexed incidence-balance formula applies.
  calc
    (P.incidenceMatrix *ᵥ arcCoordinates x) i
        = (M *ᵥ ((LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin A)) (arcCoordinates x)))
            ((Fintype.equivFin V).symm i) := by
              simpa [ShortestPathLinearProgram.incidenceMatrix, M] using hmul
    _ = (M *ᵥ x) ((Fintype.equivFin V).symm i) := by rw [hcoords]
    _ = NetworkFlow.incoming P.head x ((Fintype.equivFin V).symm i) -
          NetworkFlow.outgoing P.tail x ((Fintype.equivFin V).symm i) := by
            simp [M, digraph_incidence_matrix_mulVec_apply]

/-- An arc vector is feasible exactly when the terminals are distinct and its reindexed
coordinates lie in standard equality form for the head-minus-tail incidence matrix with
right-hand side `-P.balanceCoordinates`. -/
theorem isFeasible_iff_mem_standardEqualityForm
    (P : ShortestPathLinearProgram V A) (x : A → ℝ) :
    P.IsFeasible x ↔
      P.s ≠ P.t ∧
        arcCoordinates x ∈ LinearProgramming.standardEqualityForm P.incidenceMatrix (-P.balanceCoordinates) := by
  classical
  constructor
  · intro hx
    rcases hx with ⟨hxflow, hxvalue⟩
    have hst : P.s ≠ P.t :=
      ShortestPathLinearProgram.IsFeasible.source_ne_sink (P := P) (x := x) ⟨hxflow, hxvalue⟩
    refine ⟨hst, ?_⟩
    rw [LinearProgramming.mem_standardEqualityForm_iff]
    refine ⟨?_, ?_⟩
    · ext i
      let v : V := (Fintype.equivFin V).symm i
      -- Evaluate the reindexed balance equation at the vertex represented by `i`.
      rw [incidenceMatrix_mulVec_arcCoordinates_apply]
      by_cases hvs : v = P.s
      · -- At the source, unit flow means incoming minus outgoing equals `-1`.
        -- At the source, unit flow means incoming minus outgoing equals `-1`.
        have hsource :
            NetworkFlow.incoming P.head x P.s - NetworkFlow.outgoing P.tail x P.s = -1 := by
          unfold NetworkFlow.stFlowValue at hxvalue
          linarith
        simpa [ShortestPathLinearProgram.balanceCoordinates,
          ShortestPathLinearProgram.balanceRhs, v, hvs, hst] using hsource
      · by_cases hvt : v = P.t
        · -- At the sink, the sink-balance identity converts the unit value into `+1`.
          -- At the sink, the sink-balance identity converts the unit value into `+1`.
          have hsink :
              NetworkFlow.incoming P.head x P.t - NetworkFlow.outgoing P.tail x P.t = 1 := by
            simpa [hxvalue] using (NetworkFlow.stFlowValue_eq_sinkBalance hxflow).symm
          have hts : P.t ≠ P.s := fun hts ↦ hst hts.symm
          simpa [ShortestPathLinearProgram.balanceCoordinates,
            ShortestPathLinearProgram.balanceRhs, v, hvt, hts] using hsink
        · -- Every other row vanishes by flow conservation away from source and sink.
          have hcons : NetworkFlow.incoming P.head x v = NetworkFlow.outgoing P.tail x v :=
            hxflow.conservation v hvs hvt
          simpa [ShortestPathLinearProgram.balanceCoordinates,
            ShortestPathLinearProgram.balanceRhs, v, hvs, hvt] using (sub_eq_zero.mpr hcons)
    · intro i
      -- Nonnegativity is preserved by the canonical arc-coordinate reindexing.
      simpa [arcCoordinates] using hxflow.nonneg ((Fintype.equivFin A).symm i)
  · rintro ⟨hst, hxstd⟩
    rw [LinearProgramming.mem_standardEqualityForm_iff] at hxstd
    rcases hxstd with ⟨hbalance, hnonneg⟩
    refine ⟨?_, ?_⟩
    · refine
        { nonneg := ?_
          conservation := ?_ }
      · intro a
        -- Read the nonnegativity constraint back through the arc-coordinate equivalence.
        simpa [arcCoordinates] using hnonneg (Fintype.equivFin A a)
      · intro v hvs hvt
        have hv :=
          congrFun hbalance (Fintype.equivFin V v)
        rw [incidenceMatrix_mulVec_arcCoordinates_apply] at hv
        have hzero :
            NetworkFlow.incoming P.head x v - NetworkFlow.outgoing P.tail x v = 0 := by
          simpa [ShortestPathLinearProgram.balanceCoordinates,
            ShortestPathLinearProgram.balanceRhs, hvs, hvt] using hv
        exact sub_eq_zero.mp hzero
    · have hsource :=
        congrFun hbalance (Fintype.equivFin V P.s)
      rw [incidenceMatrix_mulVec_arcCoordinates_apply] at hsource
      -- The source row equals `-1`, so the net flow leaving the source is `1`.
      have hsource_balance :
          NetworkFlow.incoming P.head x P.s - NetworkFlow.outgoing P.tail x P.s = -1 := by
        simpa [ShortestPathLinearProgram.balanceCoordinates,
          ShortestPathLinearProgram.balanceRhs, hst] using hsource
      unfold NetworkFlow.stFlowValue
      linarith

/-- The connected component of the reindexed vertex `i` in the underlying undirected support graph
of `P`. -/
@[expose]
noncomputable def vertexComponent
    (P : ShortestPathLinearProgram V A) (i : Fin (Fintype.card V)) :
    let G := P.digraph.toSimpleGraphInclusive
    G.ConnectedComponent :=
  let G := P.digraph.toSimpleGraphInclusive
  G.connectedComponentMk ((Fintype.equivFin V).symm i)

/-- A row set `R` is component-reduced when its complement contains exactly one reindexed vertex
from each connected component of the underlying undirected support graph of `P`. Equivalently,
the corresponding balance subsystem deletes one redundant node equation per connected component. -/
@[expose]
def IsComponentReducedRowSet
    (P : ShortestPathLinearProgram V A) (R : Finset (Fin (Fintype.card V))) : Prop :=
  let G := P.digraph.toSimpleGraphInclusive
  ∀ c : G.ConnectedComponent, ∃! i : Fin (Fintype.card V), i ∉ R ∧ P.vertexComponent i = c

/-- The incidence matrix with precisely the rows in `R` retained, reindexed by `Fin R.card`. -/
@[expose]
noncomputable def restrictedIncidenceMatrix
    (P : ShortestPathLinearProgram V A) (R : Finset (Fin (Fintype.card V))) :
    Matrix (Fin R.card) (Fin (Fintype.card A)) ℝ :=
  let M : Matrix {i : Fin (Fintype.card V) // i ∈ R} (Fin (Fintype.card A)) ℝ :=
    P.incidenceMatrix.submatrix Subtype.val id
  Matrix.reindex (Fintype.equivFinOfCardEq (Fintype.card_coe R)) (Equiv.refl _) M

/-- The negated balance vector restricted to the rows in `R` and reindexed by `Fin R.card`,
using the sign of the head-minus-tail incidence matrix. -/
@[expose]
noncomputable def restrictedBalanceRhs
    (P : ShortestPathLinearProgram V A) (R : Finset (Fin (Fintype.card V))) :
    Fin R.card → ℝ :=
  fun i ↦
    (-P.balanceCoordinates) ((Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm i).1

/-- The objective value of the shortest-path linear program at the arc vector `x`. -/
@[expose]
def objective (P : ShortestPathLinearProgram V A) (x : A → ℝ) : ℝ :=
  ∑ a, P.length a * x a

/-- An optimal solution of the shortest-path linear program is a feasible arc vector minimizing
the objective value among all feasible arc vectors. -/
@[expose]
def IsOptimalSolution (P : ShortestPathLinearProgram V A) (x : A → ℝ) : Prop :=
  P.IsFeasible x ∧ ∀ y, P.IsFeasible y → P.objective x ≤ P.objective y

/-- The shortest-path linear program has a feasible solution when some arc vector satisfies the
source-sink balance constraints. -/
@[expose]
def HasFeasibleSolution (P : ShortestPathLinearProgram V A) : Prop :=
  ∃ x, P.IsFeasible x

/-- The shortest-path linear program has an optimal solution when some feasible arc vector is
objective-minimizing. -/
@[expose]
def HasOptimalSolution (P : ShortestPathLinearProgram V A) : Prop :=
  ∃ x, P.IsOptimalSolution x

/-- The shortest-path linear program is unbounded when its objective is unbounded below on the
feasible region. -/
@[expose]
def IsUnbounded (P : ShortestPathLinearProgram V A) : Prop :=
  ∀ r : ℝ, ∃ x, P.IsFeasible x ∧ P.objective x ≤ r

/-- An arc vector is basic feasible when its coordinates are basic feasible for a balance system
with exactly one vertex row omitted from each connected component of the underlying undirected
graph. -/
@[expose]
def IsBasicFeasibleSolution (P : ShortestPathLinearProgram V A) (x : A → ℝ) : Prop :=
  ∃ R : Finset (Fin (Fintype.card V)),
    P.IsComponentReducedRowSet R ∧
      LinearProgramming.IsBasicFeasibleSolution (P.restrictedIncidenceMatrix R) (P.restrictedBalanceRhs R)
        (arcCoordinates x)

/-- Unfolding `P.IsBasicFeasibleSolution x` gives a component-reduced balance subsystem whose
reduced incidence system realizes the arc coordinates of `x` as a basic feasible solution. -/
theorem isBasicFeasibleSolution_iff
    (P : ShortestPathLinearProgram V A) (x : A → ℝ) :
    P.IsBasicFeasibleSolution x ↔
      ∃ R : Finset (Fin (Fintype.card V)),
        P.IsComponentReducedRowSet R ∧
          LinearProgramming.IsBasicFeasibleSolution (P.restrictedIncidenceMatrix R) (P.restrictedBalanceRhs R)
            (arcCoordinates x) := by
  classical
  rfl

/-- A basic optimal solution is an optimal solution whose coordinate vector is basic for some
component-reduced balance system of the shortest-path linear program. -/
@[expose]
def IsBasicOptimalSolution (P : ShortestPathLinearProgram V A) (x : A → ℝ) : Prop :=
  P.IsBasicFeasibleSolution x ∧ P.IsOptimalSolution x

/-- Unfolding `P.IsBasicOptimalSolution x` gives component-reduced basicity together with
optimality. -/
theorem isBasicOptimalSolution_iff
    (P : ShortestPathLinearProgram V A) (x : A → ℝ) :
    P.IsBasicOptimalSolution x ↔
      P.IsBasicFeasibleSolution x ∧ P.IsOptimalSolution x := by
  rfl

end Basic

end Flow

end ShortestPathLinearProgram

variable [Fintype A]

/-- The arc-multiplicity vector attached to a walk list records how many
times each arc occurs in that list. -/
@[expose]
noncomputable def ShortestPathLinearProgram.walkArcVector : List A → A → ℝ
  | [] => 0
  | a :: p => fun b ↦
      (@ite ℝ (b = a) (Classical.decEq A b a) 1 0) + ShortestPathLinearProgram.walkArcVector p b

open ShortestPathLinearProgram (walkArcVector)

/-- The walk arc vector is coordinatewise nonnegative. -/
private theorem walkArcVector_nonneg (p : List A) (a : A) :
    0 ≤ walkArcVector p a := by
  classical
  induction p generalizing a with
  | nil =>
      -- The empty walk contributes no arcs.
      simp [walkArcVector]
  | cons b p ih =>
      -- Each recursive step adds one nonnegative singleton indicator.
      by_cases h : a = b
      · have hnonneg : 0 ≤ walkArcVector p a := ih a
        subst h
        simpa [walkArcVector] using add_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hnonneg
      · simpa [walkArcVector, h] using
          add_nonneg (show (0 : ℝ) ≤ 0 by norm_num) (ih a)

open scoped Classical in
/-- The single-arc indicator contributes one unit of incoming flow exactly
at the head of that arc. -/
private theorem incomingFlow_singleArc
    (head : A → V) (a : A) (w : V) :
    NetworkFlow.incoming head (fun b ↦ if b = a then (1 : ℝ) else 0) w =
      if w = head a then 1 else 0 := by
  classical
  -- Collapse the incoming-arc fiber against the singleton indicator at `a`.
  rw [NetworkFlow.incoming_def]
  by_cases ha : a ∈ NetworkFlow.incomingArcs head w
  · rw [Finset.sum_eq_single a]
    · have hmem : head a = w := by simpa using ha
      simpa [hmem]
    · intro b hb hba
      simp [hba]
    · simpa using ha
  · rw [Finset.sum_eq_zero]
    · have hnot : head a ≠ w := by
        simpa [NetworkFlow.mem_incomingArcs_iff] using ha
      have hnot' : w ≠ head a := fun hw ↦ hnot hw.symm
      simpa [hnot']
    · intro b hb
      have hb_ne : b ≠ a := by
        intro hba
        apply ha
        simpa [hba] using hb
      simp [hb_ne]

open scoped Classical in
/-- The single-arc indicator contributes one unit of outgoing flow exactly
at the tail of that arc. -/
private theorem outgoingFlow_singleArc
    (tail : A → V) (a : A) (w : V) :
    NetworkFlow.outgoing tail (fun b ↦ if b = a then (1 : ℝ) else 0) w =
      if w = tail a then 1 else 0 := by
  classical
  -- Collapse the outgoing-arc fiber against the singleton indicator at `a`.
  rw [NetworkFlow.outgoing_def]
  by_cases ha : a ∈ NetworkFlow.outgoingArcs tail w
  · rw [Finset.sum_eq_single a]
    · have hmem : tail a = w := by simpa using ha
      simpa [hmem]
    · intro b hb hba
      simp [hba]
    · simpa using ha
  · rw [Finset.sum_eq_zero]
    · have hnot : tail a ≠ w := by
        simpa [NetworkFlow.mem_outgoingArcs_iff] using ha
      have hnot' : w ≠ tail a := fun hw ↦ hnot hw.symm
      simpa [hnot']
    · intro b hb
      have hb_ne : b ≠ a := by
        intro hba
        apply ha
        simpa [hba] using hb
      simp [hb_ne]

open scoped Classical in
/-- Incoming flow over a walk multiplicity vector splits into the head
contribution of the first arc plus the incoming flow of the tail walk. -/
private theorem incomingFlow_walkArcVector_cons
    (P : ShortestPathLinearProgram V A) (a : A) (p : List A) (w : V) :
    NetworkFlow.incoming P.head (walkArcVector (a :: p)) w =
      NetworkFlow.incoming P.head (walkArcVector p) w + (if w = P.head a then 1 else 0) := by
  classical
  -- Expand the recursive walk vector and separate the singleton contribution from the tail walk.
  calc
    NetworkFlow.incoming P.head (walkArcVector (a :: p)) w
        = Finset.sum (NetworkFlow.incomingArcs P.head w)
            (fun b ↦ (if b = a then 1 else 0) + walkArcVector p b) := by
            rw [walkArcVector, NetworkFlow.incoming_def]
    _ = Finset.sum (NetworkFlow.incomingArcs P.head w) (fun b ↦ if b = a then 1 else 0) +
          Finset.sum (NetworkFlow.incomingArcs P.head w) (walkArcVector p) := by
            rw [Finset.sum_add_distrib]
    _ = NetworkFlow.incoming P.head (fun b ↦ if b = a then 1 else 0) w +
          NetworkFlow.incoming P.head (walkArcVector p) w := by
            rw [NetworkFlow.incoming_def, NetworkFlow.incoming_def]
    _ = NetworkFlow.incoming P.head (walkArcVector p) w + (if w = P.head a then 1 else 0) := by
          rw [incomingFlow_singleArc]
          ring

open scoped Classical in
/-- Outgoing flow over a walk multiplicity vector splits into the tail
contribution of the first arc plus the outgoing flow of the tail walk. -/
private theorem outgoingFlow_walkArcVector_cons
    (P : ShortestPathLinearProgram V A) (a : A) (p : List A) (w : V) :
    NetworkFlow.outgoing P.tail (walkArcVector (a :: p)) w =
      NetworkFlow.outgoing P.tail (walkArcVector p) w + (if w = P.tail a then 1 else 0) := by
  classical
  -- Expand the recursive walk vector and separate the singleton contribution from the tail walk.
  calc
    NetworkFlow.outgoing P.tail (walkArcVector (a :: p)) w
        = Finset.sum (NetworkFlow.outgoingArcs P.tail w)
            (fun b ↦ (if b = a then 1 else 0) + walkArcVector p b) := by
            rw [walkArcVector, NetworkFlow.outgoing_def]
    _ = Finset.sum (NetworkFlow.outgoingArcs P.tail w) (fun b ↦ if b = a then 1 else 0) +
          Finset.sum (NetworkFlow.outgoingArcs P.tail w) (walkArcVector p) := by
            rw [Finset.sum_add_distrib]
    _ = NetworkFlow.outgoing P.tail (fun b ↦ if b = a then 1 else 0) w +
          NetworkFlow.outgoing P.tail (walkArcVector p) w := by
            rw [NetworkFlow.outgoing_def, NetworkFlow.outgoing_def]
    _ = NetworkFlow.outgoing P.tail (walkArcVector p) w + (if w = P.tail a then 1 else 0) := by
          rw [outgoingFlow_singleArc]
          ring

open scoped Classical in
/-- The multiplicity vector of a directed walk has an endpoint
imbalance `δ_v - δ_u`. -/
private theorem directedWalk_balance
    (P : ShortestPathLinearProgram V A) :
    ∀ {u v : V} {p : List A}, P.IsDirectedWalkFromTo u v p →
      ∀ w,
        NetworkFlow.incoming P.head (walkArcVector p) w -
          NetworkFlow.outgoing P.tail (walkArcVector p) w =
            (if w = v then 1 else 0) - (if w = u then 1 else 0)
  | u, v, [], hp, w => by
      classical
      subst hp
      -- The empty walk has zero imbalance at every vertex.
      simp [walkArcVector, NetworkFlow.incoming_def, NetworkFlow.outgoing_def]
  | u, v, a :: p, hp, w => by
      classical
      rcases hp with ⟨htail, hpTail⟩
      have ih := directedWalk_balance (P := P) hpTail w
      -- The first arc changes the imbalance by one unit at its head and tail.
      rw [incomingFlow_walkArcVector_cons, outgoingFlow_walkArcVector_cons, htail]
      calc
        (NetworkFlow.incoming P.head (walkArcVector p) w + (if w = P.head a then 1 else 0)) -
            (NetworkFlow.outgoing P.tail (walkArcVector p) w + (if w = u then 1 else 0))
            =
              (NetworkFlow.incoming P.head (walkArcVector p) w -
                  NetworkFlow.outgoing P.tail (walkArcVector p) w) +
                ((if w = P.head a then 1 else 0) - (if w = u then 1 else 0)) := by
                  classical
                  ring
        _ =
              ((if w = v then 1 else 0) - (if w = P.head a then 1 else 0)) +
                ((if w = P.head a then 1 else 0) - (if w = u then 1 else 0)) := by
                  rw [ih]
        _ = (if w = v then 1 else 0) - (if w = u then 1 else 0) := by
              ring

/-- `NetworkFlow.incoming` is additive in the arc vector. -/
private theorem incomingFlow_add
    (head : A → V) (x y : A → ℝ) (w : V) :
    NetworkFlow.incoming head (x + y) w = NetworkFlow.incoming head x w + NetworkFlow.incoming head y w := by
  classical
  rw [NetworkFlow.incoming_def, NetworkFlow.incoming_def,
    NetworkFlow.incoming_def]
  simpa [Pi.add_apply] using
    (Finset.sum_add_distrib : _)

/-- `NetworkFlow.outgoing` is additive in the arc vector. -/
private theorem outgoingFlow_add
    (tail : A → V) (x y : A → ℝ) (w : V) :
    NetworkFlow.outgoing tail (x + y) w = NetworkFlow.outgoing tail x w + NetworkFlow.outgoing tail y w := by
  classical
  rw [NetworkFlow.outgoing_def, NetworkFlow.outgoing_def,
    NetworkFlow.outgoing_def]
  simpa [Pi.add_apply] using
    (Finset.sum_add_distrib : _)

/-- `NetworkFlow.incoming` commutes with scalar multiplication. -/
private theorem incomingFlow_smul
    (head : A → V) (μ : ℝ) (x : A → ℝ) (w : V) :
    NetworkFlow.incoming head (μ • x) w = μ * NetworkFlow.incoming head x w := by
  classical
  rw [NetworkFlow.incoming_def, NetworkFlow.incoming_def]
  simp [Pi.smul_apply, Finset.mul_sum]

/-- `NetworkFlow.outgoing` commutes with scalar multiplication. -/
private theorem outgoingFlow_smul
    (tail : A → V) (μ : ℝ) (x : A → ℝ) (w : V) :
    NetworkFlow.outgoing tail (μ • x) w = μ * NetworkFlow.outgoing tail x w := by
  classical
  rw [NetworkFlow.outgoing_def, NetworkFlow.outgoing_def]
  simp [Pi.smul_apply, Finset.mul_sum]

/-- `NetworkFlow.incoming` commutes with subtraction of arc vectors. -/
private theorem incomingFlow_sub
    (head : A → V) (x y : A → ℝ) (w : V) :
    NetworkFlow.incoming head (x - y) w = NetworkFlow.incoming head x w - NetworkFlow.incoming head y w := by
  classical
  have hneg :
      NetworkFlow.incoming head (-y) w = -NetworkFlow.incoming head y w := by
    simpa using (incomingFlow_smul head (-1 : ℝ) y w)
  calc
    NetworkFlow.incoming head (x - y) w = NetworkFlow.incoming head x w + NetworkFlow.incoming head (-y) w := by
      simpa [sub_eq_add_neg] using (incomingFlow_add head x (-y) w)
    _ = NetworkFlow.incoming head x w - NetworkFlow.incoming head y w := by rw [hneg, sub_eq_add_neg]

/-- `NetworkFlow.outgoing` commutes with subtraction of arc vectors. -/
private theorem outgoingFlow_sub
    (tail : A → V) (x y : A → ℝ) (w : V) :
    NetworkFlow.outgoing tail (x - y) w = NetworkFlow.outgoing tail x w - NetworkFlow.outgoing tail y w := by
  classical
  have hneg :
      NetworkFlow.outgoing tail (-y) w = -NetworkFlow.outgoing tail y w := by
    simpa using (outgoingFlow_smul tail (-1 : ℝ) y w)
  calc
    NetworkFlow.outgoing tail (x - y) w = NetworkFlow.outgoing tail x w + NetworkFlow.outgoing tail (-y) w := by
      simpa [sub_eq_add_neg] using (outgoingFlow_add tail x (-y) w)
    _ = NetworkFlow.outgoing tail x w - NetworkFlow.outgoing tail y w := by rw [hneg, sub_eq_add_neg]

/-- Nonnegative arc values give a nonnegative incoming-flow total at every
vertex. -/
private theorem incomingFlow_nonneg
    (head : A → V) {x : A → ℝ}
    (hxnonneg : ∀ a, 0 ≤ x a) (w : V) :
    0 ≤ NetworkFlow.incoming head x w := by
  classical
  rw [NetworkFlow.incoming_def]
  exact Finset.sum_nonneg fun a _ ↦ hxnonneg a

/-- Nonnegative arc values give a nonnegative outgoing-flow total at every
vertex. -/
private theorem outgoingFlow_nonneg
    (tail : A → V) {x : A → ℝ}
    (hxnonneg : ∀ a, 0 ≤ x a) (w : V) :
    0 ≤ NetworkFlow.outgoing tail x w := by
  classical
  rw [NetworkFlow.outgoing_def]
  exact Finset.sum_nonneg fun a _ ↦ hxnonneg a

/-- A positive sum of nonnegative terms contains a positive summand. -/
private theorem exists_pos_of_sum_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ)
    (hnonneg : ∀ i ∈ s, 0 ≤ f i)
    (hsum : 0 < s.sum f) :
    ∃ i ∈ s, 0 < f i := by
  classical
  by_contra h
  have hnonpos : ∀ i ∈ s, f i ≤ 0 := by
    intro i hi
    by_contra hpos
    exact h ⟨i, hi, lt_of_not_ge hpos⟩
  have hzero : ∀ i ∈ s, f i = 0 := by
    intro i hi
    linarith [hnonneg i hi, hnonpos i hi]
  have hsum_zero : s.sum f = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    exact hzero i hi
  linarith

/-- A positive incoming-flow total is witnessed by a positive incoming
arc. -/
private theorem exists_positive_incoming_arc_of_incomingFlow_pos
    (P : ShortestPathLinearProgram V A) {x : A → ℝ} {v : V}
    (hxnonneg : ∀ a, 0 ≤ x a)
    (hin : 0 < NetworkFlow.incoming P.head x v) :
    ∃ a ∈ NetworkFlow.incomingArcs P.head v, 0 < x a := by
  classical
  rw [NetworkFlow.incoming_def] at hin
  exact exists_pos_of_sum_pos (NetworkFlow.incomingArcs P.head v) x (fun a _ ↦ hxnonneg a) hin

/-- A positive outgoing-flow total is witnessed by a positive outgoing
arc. -/
private theorem exists_positive_outgoing_arc_of_outgoingFlow_pos
    (P : ShortestPathLinearProgram V A) {x : A → ℝ} {v : V}
    (hxnonneg : ∀ a, 0 ≤ x a)
    (hout : 0 < NetworkFlow.outgoing P.tail x v) :
    ∃ a ∈ NetworkFlow.outgoingArcs P.tail v, 0 < x a := by
  classical
  rw [NetworkFlow.outgoing_def] at hout
  exact exists_pos_of_sum_pos (NetworkFlow.outgoingArcs P.tail v) x (fun a _ ↦ hxnonneg a) hout

/-- A positive incoming arc forces strictly positive incoming flow. -/
private theorem incomingFlow_pos_of_exists_positive_arc
    (P : ShortestPathLinearProgram V A) {x : A → ℝ} {v : V}
    (hxnonneg : ∀ a, 0 ≤ x a)
    (hin : ∃ a ∈ NetworkFlow.incomingArcs P.head v, 0 < x a) :
    0 < NetworkFlow.incoming P.head x v := by
  classical
  rcases hin with ⟨a, ha, hxa⟩
  rw [NetworkFlow.incoming_def]
  have hle : x a ≤ (NetworkFlow.incomingArcs P.head v).sum x := by
    exact Finset.single_le_sum (fun b hb ↦ hxnonneg b) ha
  exact lt_of_lt_of_le hxa hle

/-- A positive outgoing arc forces strictly positive outgoing flow. -/
private theorem outgoingFlow_pos_of_exists_positive_arc
    (P : ShortestPathLinearProgram V A) {x : A → ℝ} {v : V}
    (hxnonneg : ∀ a, 0 ≤ x a)
    (hout : ∃ a ∈ NetworkFlow.outgoingArcs P.tail v, 0 < x a) :
    0 < NetworkFlow.outgoing P.tail x v := by
  classical
  rcases hout with ⟨a, ha, hxa⟩
  rw [NetworkFlow.outgoing_def]
  have hle : x a ≤ (NetworkFlow.outgoingArcs P.tail v).sum x := by
    exact Finset.single_le_sum (fun b hb ↦ hxnonneg b) ha
  exact lt_of_lt_of_le hxa hle

/-- Every feasible unit flow has a positive outgoing arc at the source. -/
private theorem exists_positive_outgoing_arc_at_source
    (P : ShortestPathLinearProgram V A) {x : A → ℝ}
    (hx : P.IsFeasible x) :
    ∃ a ∈ NetworkFlow.outgoingArcs P.tail P.s, 0 < x a := by
  classical
  rcases hx with ⟨hxflow, hxvalue⟩
  have hin_nonneg :
      0 ≤ NetworkFlow.incoming P.head x P.s :=
    incomingFlow_nonneg P.head hxflow.nonneg P.s
  have hout_pos :
      0 < NetworkFlow.outgoing P.tail x P.s := by
    -- The source value equation is `outgoing - incoming = 1`.
    unfold NetworkFlow.stFlowValue at hxvalue
    linarith
  exact exists_positive_outgoing_arc_of_outgoingFlow_pos P hxflow.nonneg hout_pos

/-- Every feasible unit flow has a positive incoming arc at the sink. -/
private theorem exists_positive_incoming_arc_at_sink
    (P : ShortestPathLinearProgram V A) {x : A → ℝ}
    (hx : P.IsFeasible x) :
    ∃ a ∈ NetworkFlow.incomingArcs P.head P.t, 0 < x a := by
  classical
  rcases hx with ⟨hxflow, hxvalue⟩
  have hout_nonneg :
      0 ≤ NetworkFlow.outgoing P.tail x P.t :=
    outgoingFlow_nonneg P.tail hxflow.nonneg P.t
  have hin_pos :
      0 < NetworkFlow.incoming P.head x P.t := by
    -- The sink balance identity is the same unit value written with opposite sign convention.
    have hsink :
        NetworkFlow.stFlowValue P.tail P.head P.s x =
          NetworkFlow.incoming P.head x P.t - NetworkFlow.outgoing P.tail x P.t :=
      NetworkFlow.stFlowValue_eq_sinkBalance hxflow
    linarith
  exact exists_positive_incoming_arc_of_incomingFlow_pos P hxflow.nonneg hin_pos

/-- Once positive flow reaches an internal vertex, conservation forces a
positive outgoing arc there as well. -/
private theorem exists_positive_outgoing_arc_of_positive_incoming
    (P : ShortestPathLinearProgram V A) {x : A → ℝ}
    (hx : P.IsFeasible x) {v : V}
    (hvs : v ≠ P.s) (hvt : v ≠ P.t)
    (hin : ∃ a ∈ NetworkFlow.incomingArcs P.head v, 0 < x a) :
    ∃ a ∈ NetworkFlow.outgoingArcs P.tail v, 0 < x a := by
  classical
  rcases hx with ⟨hxflow, hxvalue⟩
  have hin_pos :
      0 < NetworkFlow.incoming P.head x v :=
    incomingFlow_pos_of_exists_positive_arc P hxflow.nonneg hin
  have hout_pos :
      0 < NetworkFlow.outgoing P.tail x v := by
    -- At internal vertices, feasibility identifies incoming and outgoing flow.
    rw [← hxflow.conservation v hvs hvt]
    exact hin_pos
  exact exists_positive_outgoing_arc_of_outgoingFlow_pos P hxflow.nonneg hout_pos

open scoped Classical in
/-- The objective of a walk multiplicity vector is exactly the total
length of the walk. -/
private theorem objective_walkArcVector_eq_pathLength
    (P : ShortestPathLinearProgram V A) :
    ∀ p : List A, P.objective (walkArcVector p) = P.pathLength p
  | [] => by
      -- The empty walk contributes zero objective and zero path length.
      simp [ShortestPathLinearProgram.objective, ShortestPathLinearProgram.pathLength, walkArcVector]
  | a :: p => by
      classical
      -- Split off the first-arc contribution and apply the induction hypothesis to the tail walk.
      rw [ShortestPathLinearProgram.objective, ShortestPathLinearProgram.pathLength, walkArcVector]
      simp only [List.map_cons, List.sum_cons]
      calc
        ∑ b, P.length b * ((if b = a then 1 else 0) + walkArcVector p b)
            = ∑ b, (P.length b * (if b = a then 1 else 0) +
                P.length b * walkArcVector p b) := by
                  classical
                  refine Finset.sum_congr rfl ?_
                  intro b hb
                  ring
        _ = (∑ b, P.length b * (if b = a then 1 else 0)) +
              ∑ b, P.length b * walkArcVector p b := by
                rw [Finset.sum_add_distrib]
        _ = P.length a + ∑ b, P.length b * walkArcVector p b := by
              simp
        _ = P.length a + P.pathLength p := by
              have ih := objective_walkArcVector_eq_pathLength (P := P) p
              simpa [ShortestPathLinearProgram.objective] using
                congrArg (fun r ↦ P.length a + r) ih

/-- Adding a scalar multiple of a closed-walk multiplicity vector changes
the objective by that scalar times the walk length. -/
private theorem objective_add_smul_walkArcVector
    (P : ShortestPathLinearProgram V A) (x : A → ℝ) (μ : ℝ) (p : List A) :
    P.objective (x + μ • walkArcVector p) =
      P.objective x + μ * P.pathLength p := by
  classical
  -- Expand the objective coordinatewise and factor out the scalar contribution.
  unfold ShortestPathLinearProgram.objective
  calc
    ∑ a, P.length a * (x a + (μ • walkArcVector p) a)
        = ∑ a, (P.length a * x a + μ * (P.length a * walkArcVector p a)) := by
            refine Finset.sum_congr rfl ?_
            intro a ha
            simp [Pi.smul_apply]
            ring
    _ = (∑ a, P.length a * x a) + ∑ a, μ * (P.length a * walkArcVector p a) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ a, P.length a * x a) + μ * ∑ a, P.length a * walkArcVector p a := by
          rw [← Finset.mul_sum]
    _ = (∑ a, P.length a * x a) + μ * P.pathLength p := by
          have hwalk :
              ∑ a, P.length a * walkArcVector p a = P.pathLength p := by
            simpa [ShortestPathLinearProgram.objective] using
              objective_walkArcVector_eq_pathLength (P := P) p
          rw [hwalk]
    _ = P.objective x + μ * P.pathLength p := by
          rfl

/-- The shortest-path objective is linear with respect to scalar
multiplication of arc vectors. -/
private theorem objective_smul
    (P : ShortestPathLinearProgram V A) (μ : ℝ) (x : A → ℝ) :
    P.objective (μ • x) = μ * P.objective x := by
  classical
  unfold ShortestPathLinearProgram.objective
  calc
    ∑ a, P.length a * (μ * x a) = ∑ a, μ * (P.length a * x a) := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      ring
    _ = μ * ∑ a, P.length a * x a := by rw [Finset.mul_sum]

/-- The finite set of vertices consisting of the source, sink, and all
endpoints of arcs of `P`. -/
private noncomputable def relevantVertices (P : ShortestPathLinearProgram V A) : Finset V :=
  let _ : DecidableEq V := Classical.decEq V
  insert P.s (insert P.t (NetworkFlow.circuitVertices P.tail P.head Finset.univ))

/-- Every tail endpoint of an arc of `P` belongs to `P.relevantVertices`.
-/
private theorem tail_mem_relevantVertices
    (P : ShortestPathLinearProgram V A) (a : A) :
    P.tail a ∈ relevantVertices P := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    ((NetworkFlow.mem_circuitVertices_iff _ _ _ _).2
      ((NetworkFlow.mem_circuitVertexSet_iff _ _ _ _).2
        ⟨a, Finset.mem_univ a, Or.inl rfl⟩)))

/-- Every head endpoint of an arc of `P` belongs to `P.relevantVertices`.
-/
private theorem head_mem_relevantVertices
    (P : ShortestPathLinearProgram V A) (a : A) :
    P.head a ∈ relevantVertices P := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    ((NetworkFlow.mem_circuitVertices_iff _ _ _ _).2
      ((NetworkFlow.mem_circuitVertexSet_iff _ _ _ _).2
        ⟨a, Finset.mem_univ a, Or.inr rfl⟩)))

/-- A directed walk started inside `P.relevantVertices` never leaves that
finite vertex set. -/
private theorem mem_relevantVertices_of_mem_walkVerticesFrom
    (P : ShortestPathLinearProgram V A) :
    ∀ {u v : V} {p : List A},
      u ∈ relevantVertices P →
        P.IsDirectedWalkFromTo u v p →
          ∀ w ∈ P.walkVerticesFrom u p, w ∈ relevantVertices P
  | u, v, [], hu, hp, w, hw => by
      -- The empty walk only visits its starting vertex.
      simp [ShortestPathLinearProgram.walkVerticesFrom] at hw
      simpa [hw] using hu
  | u, v, a :: p, hu, hp, w, hw => by
      rcases hp with ⟨htail, hpTail⟩
      -- The recursive walk either stays at the current vertex or moves to the head of the first
      -- arc, which is again relevant.
      simp [ShortestPathLinearProgram.walkVerticesFrom] at hw
      rcases hw with rfl | hwTail
      · exact hu
      · exact
          mem_relevantVertices_of_mem_walkVerticesFrom P
            (head_mem_relevantVertices P a) hpTail w hwTail

/-- A simple directed walk has length at most the cardinality of the
global finite vertex set of `P`. -/
private theorem walkVerticesFrom_length_le_relevantVertices_card
    (P : ShortestPathLinearProgram V A)
    {u v : V} {p : List A}
    (hu : u ∈ relevantVertices P)
    (hp : P.IsDirectedWalkFromTo u v p)
    (hnodup : (P.walkVerticesFrom u p).Nodup) :
    (P.walkVerticesFrom u p).length ≤ (relevantVertices P).card := by
  classical
  have hsubset :
      (P.walkVerticesFrom u p).toFinset ⊆ relevantVertices P := by
    intro w hw
    exact mem_relevantVertices_of_mem_walkVerticesFrom P hu hp w (List.mem_toFinset.mp hw)
  have hcard : (P.walkVerticesFrom u p).toFinset.card ≤ (relevantVertices P).card :=
    Finset.card_le_card hsubset
  have htoFinset :
      (P.walkVerticesFrom u p).toFinset.card = (P.walkVerticesFrom u p).length := by
    simpa using List.toFinset_card_of_nodup hnodup
  rw [← htoFinset]
  exact hcard

/-- Every arc occurring in a directed walk contributes its tail vertex to
the visited-vertex list of that walk. -/
private theorem tail_mem_walkVerticesFrom_of_mem
    (P : ShortestPathLinearProgram V A) :
    ∀ {u v : V} {p : List A}, P.IsDirectedWalkFromTo u v p →
      ∀ {a : A}, a ∈ p → P.tail a ∈ P.walkVerticesFrom u p
  | _, _, [], hwalk, _, hmem => by
      cases hmem
  | u, v, b :: p, hwalk, a, hmem => by
      rcases hwalk with ⟨hbu, hp⟩
      -- Split according to whether the requested arc is the first arc or lies in the tail walk.
      rw [ShortestPathLinearProgram.walkVerticesFrom]
      rcases List.mem_cons.mp hmem with rfl | hmemTail
      · simp [hbu]
      · exact List.mem_cons_of_mem _ (tail_mem_walkVerticesFrom_of_mem P hp hmemTail)

/-- A directed walk with no repeated visited vertices cannot reuse an
arc, because reusing an arc would repeat its tail vertex. -/
private theorem directedWalk_nodup_of_verticesNodup
    (P : ShortestPathLinearProgram V A) :
    ∀ {u v : V} {p : List A}, P.IsDirectedWalkFromTo u v p →
      (P.walkVerticesFrom u p).Nodup → p.Nodup
  | _, _, [], hwalk, hverts => by
      simp
  | u, v, a :: p, hwalk, hverts => by
      rcases hwalk with ⟨hau, hp⟩
      rw [ShortestPathLinearProgram.walkVerticesFrom] at hverts
      rcases List.nodup_cons.mp hverts with ⟨hu_not_mem, htailVerts⟩
      have hpNodup := directedWalk_nodup_of_verticesNodup P hp htailVerts
      have ha_not_mem : a ∉ p := by
        intro hmem
        -- Reusing `a` would place its tail `u` later in the vertex list, contradicting nodup.
        have htailMem : P.tail a ∈ P.walkVerticesFrom (P.head a) p :=
          tail_mem_walkVerticesFrom_of_mem P hp hmem
        have huMem : u ∈ P.walkVerticesFrom (P.head a) p := by
          simpa [hau] using htailMem
        exact hu_not_mem huMem
      exact List.nodup_cons.mpr ⟨ha_not_mem, hpNodup⟩

/-- The visited-vertex list is the start vertex followed by the head
endpoints of the traversed arcs. -/
private theorem walkVerticesFrom_eq_start_cons_map_head
    (P : ShortestPathLinearProgram V A) :
    ∀ (u : V) (p : List A), P.walkVerticesFrom u p = u :: p.map P.head
  | _, [] => by
      -- The empty walk visits only its starting vertex.
      simp [ShortestPathLinearProgram.walkVerticesFrom]
  | _, a :: p => by
      -- Unfold one step and reuse the recursive description of the tail walk.
      simp [ShortestPathLinearProgram.walkVerticesFrom,
        walkVerticesFrom_eq_start_cons_map_head P (P.head a) p]

/-- The tail of the visited-vertex list is the list of head endpoints of
the traversed arcs. -/
private theorem walkVerticesFrom_tail_eq_map_head
    (P : ShortestPathLinearProgram V A) :
    ∀ (u : V) (p : List A), (P.walkVerticesFrom u p).tail = p.map P.head
  | u, p => by
      -- Read the whole visited-vertex list in the normalized `start :: heads` form.
      simpa [walkVerticesFrom_eq_start_cons_map_head]

/-- Concatenating two directed walks with matching intermediate endpoint
produces the obvious longer directed walk. -/
private theorem directedWalk_append
    (P : ShortestPathLinearProgram V A) :
    ∀ {u w v : V} {p q : List A},
      P.IsDirectedWalkFromTo u w p →
        P.IsDirectedWalkFromTo w v q →
          P.IsDirectedWalkFromTo u v (p ++ q)
  | _, _, _, [], q, hp, hq => by
      -- The empty prefix contributes no arcs, so the suffix walk is already the whole walk.
      subst hp
      simpa using hq
  | u, w, v, a :: p, q, hp, hq => by
      rcases hp with ⟨hau, hpTail⟩
      -- Keep the first arc and append the suffix recursively to the tail walk.
      refine ⟨hau, directedWalk_append P hpTail hq⟩

/-- If a directed walk from `u` to `v` visits `w`, then the arc list
splits into a prefix walk from `u` to `w` and a suffix walk from `w` to `v`. -/
private theorem directedWalk_split_at_visited_vertex
    (P : ShortestPathLinearProgram V A) :
    ∀ {u v w : V} {p : List A}, P.IsDirectedWalkFromTo u v p →
      w ∈ P.walkVerticesFrom u p →
        ∃ p₁ p₂, p = p₁ ++ p₂ ∧
          P.IsDirectedWalkFromTo u w p₁ ∧
            P.IsDirectedWalkFromTo w v p₂
  | u, v, w, [], hp, hw => by
      subst hp
      have hwu : w = u := by
        simpa [ShortestPathLinearProgram.walkVerticesFrom] using hw
      subst hwu
      -- The only visited vertex of the empty walk is its start/end point.
      refine ⟨[], [], rfl, rfl, rfl⟩
  | u, v, w, a :: p, hp, hw => by
      rcases hp with ⟨hau, hpTail⟩
      rw [ShortestPathLinearProgram.walkVerticesFrom] at hw
      rcases List.mem_cons.1 hw with rfl | hwTail
      · -- Splitting at the starting vertex leaves the whole walk in the suffix.
        refine ⟨[], a :: p, by simp, rfl, ?_⟩
        exact ⟨hau, hpTail⟩
      · rcases directedWalk_split_at_visited_vertex P hpTail hwTail with
          ⟨p₁, p₂, hpSplit, hp₁, hp₂⟩
        -- Otherwise split the tail walk recursively and restore the leading arc.
        refine ⟨a :: p₁, p₂, ?_, ?_, hp₂⟩
        · simp [hpSplit]
        · refine ⟨hau, ?_⟩
          simpa [hpSplit] using hp₁

/-- Visited vertices of concatenated directed walks are obtained by
concatenating the visited vertices of the prefix and the tail of the visited vertices of the
suffix. -/
private theorem walkVerticesFrom_append
    (P : ShortestPathLinearProgram V A) :
    ∀ {u w v : V} {p q : List A},
      P.IsDirectedWalkFromTo u w p →
        P.IsDirectedWalkFromTo w v q →
          P.walkVerticesFrom u (p ++ q) =
            P.walkVerticesFrom u p ++ (P.walkVerticesFrom w q).tail
  | _, _, _, [], q, hp, hq => by
      subst hp
      -- The empty prefix contributes only the initial vertex of the suffix walk.
      cases q with
      | nil =>
          simp [ShortestPathLinearProgram.walkVerticesFrom]
      | cons a q =>
          simp [ShortestPathLinearProgram.walkVerticesFrom]
  | u, w, v, a :: p, q, hp, hq => by
      rcases hp with ⟨hau, hpTail⟩
      -- Peel the first arc and apply the append formula recursively to the tail walk.
      simp [ShortestPathLinearProgram.walkVerticesFrom, walkVerticesFrom_append P hpTail hq]

/-- Every walk visits exactly one more vertex than the number of arcs it
contains. -/
private theorem walkVerticesFrom_length
    (P : ShortestPathLinearProgram V A) :
    ∀ (u : V) (p : List A), (P.walkVerticesFrom u p).length = p.length + 1
  | _, [] => by
      simp [ShortestPathLinearProgram.walkVerticesFrom]
  | u, a :: p => by
      -- Each additional arc adds exactly one more visited vertex.
      simp [ShortestPathLinearProgram.walkVerticesFrom, walkVerticesFrom_length P (P.head a) p]

/-- The endpoint of a directed walk always appears in its visited-vertex
list. -/
private theorem terminalVertex_mem_walkVerticesFrom
    (P : ShortestPathLinearProgram V A) :
    ∀ {u v : V} {p : List A}, P.IsDirectedWalkFromTo u v p →
      v ∈ P.walkVerticesFrom u p
  | _, _, [], hp => by
      subst hp
      -- The empty walk visits only its start/end vertex.
      simp [ShortestPathLinearProgram.walkVerticesFrom]
  | u, v, a :: p, hp => by
      rcases hp with ⟨hau, hpTail⟩
      -- The endpoint of the tail walk is still the endpoint of the whole walk.
      simp [ShortestPathLinearProgram.walkVerticesFrom,
        terminalVertex_mem_walkVerticesFrom P hpTail]

/-- A nonempty directed walk with no repeated visited vertices cannot end
where it started. -/
private theorem directedWalk_endpoint_ne_start_of_verticesNodup
    (P : ShortestPathLinearProgram V A) :
    ∀ {u v : V} {p : List A}, P.IsDirectedWalkFromTo u v p →
      p ≠ [] →
        (P.walkVerticesFrom u p).Nodup →
          v ≠ u
  | _, _, [], hp, hne, _ => by
      exact False.elim (hne rfl)
  | u, v, a :: p, hp, _, hverts => by
      rcases hp with ⟨hau, hpTail⟩
      rw [ShortestPathLinearProgram.walkVerticesFrom] at hverts
      rcases List.nodup_cons.mp hverts with ⟨hu_not_mem, _⟩
      intro hvu
      -- If the endpoint returned to the start, the tail walk would revisit the starting vertex.
      exact hu_not_mem (by simpa [hau, hvu] using terminalVertex_mem_walkVerticesFrom P hpTail)

open scoped Classical in
/-- A nonempty positive directed walk has a positive incoming arc at its
endpoint. -/
private theorem exists_positive_incoming_arc_at_walkEndpoint
    (P : ShortestPathLinearProgram V A) {y : A → ℝ} :
    ∀ {u v : V} {p : List A}, P.IsDirectedWalkFromTo u v p →
      p ≠ [] →
        (∀ b ∈ p.toFinset, 0 < y b) →
          ∃ a ∈ NetworkFlow.incomingArcs P.head v, 0 < y a
  | _, _, [], hp, hne, _ => by
      exact False.elim (hne rfl)
  | u, v, a :: p, hp, _, hpos => by
      rcases hp with ⟨hau, hpTail⟩
      by_cases hpnil : p = []
      · subst hpnil
        refine ⟨a, ?_, ?_⟩
        · exact NetworkFlow.mem_incomingArcs_iff.mpr hpTail
        · exact hpos a (by simp)
      · have hposTail : ∀ b ∈ p.toFinset, 0 < y b := by
          intro b hb
          exact hpos b (by simpa using List.mem_cons_of_mem a (by simpa using hb))
        exact exists_positive_incoming_arc_at_walkEndpoint P hpTail hpnil hposTail

open scoped Classical in
/-- If a positive directed walk tries to revisit an earlier vertex via one
more positive arc, the repeated-vertex suffix closes up to a positive directed circuit. -/
private theorem positiveWalkRepeatedVertex_yieldsCircuitSuffix
    (P : ShortestPathLinearProgram V A) {y : A → ℝ}
    {u : V} {p : List A} {a : A}
    (hp : P.IsDirectedWalkFromTo P.s u p)
    (hnodup : (P.walkVerticesFrom P.s p).Nodup)
    (hposp : ∀ b ∈ p.toFinset, 0 < y b)
    (htail : P.tail a = u)
    (hposa : 0 < y a)
    (hhead : P.head a ∈ P.walkVerticesFrom P.s p) :
    ∃ c : List A, P.IsCircuit c ∧ ∀ b ∈ c.toFinset, 0 < y b := by
  classical
  rcases directedWalk_split_at_visited_vertex P hp hhead with
    ⟨p₁, p₂, rfl, hp₁, hp₂⟩
  let w := P.head a
  let c : List A := p₂ ++ [a]
  have hsingle : P.IsDirectedWalkFromTo u w [a] := by
    -- The closing arc is a one-step directed walk from the current endpoint back to the repeated
    -- vertex.
    refine ⟨htail, rfl⟩
  have hwalkc : P.IsDirectedWalkFromTo w w c := by
    -- Appending the closing arc turns the suffix into a closed walk.
    simpa [c] using directedWalk_append P hp₂ hsingle
  have hsplitVertices :
      P.walkVerticesFrom P.s (p₁ ++ p₂) =
        P.walkVerticesFrom P.s p₁ ++ (P.walkVerticesFrom w p₂).tail := by
    simpa [w] using walkVerticesFrom_append P hp₁ hp₂
  have htailNodup : (P.walkVerticesFrom w p₂).tail.Nodup := by
    -- The suffix tail inherits nodup from the original walk after splitting at the repeated
    -- vertex.
    have happendNodup :
        (P.walkVerticesFrom P.s p₁ ++ (P.walkVerticesFrom w p₂).tail).Nodup := by
      simpa [hsplitVertices] using hnodup
    exact List.Nodup.of_append_right happendNodup
  have hw_mem_prefix : w ∈ P.walkVerticesFrom P.s p₁ :=
    terminalVertex_mem_walkVerticesFrom P hp₁
  have hw_not_mem_suffixTail : w ∉ (P.walkVerticesFrom w p₂).tail := by
    have happendNodup :
        (P.walkVerticesFrom P.s p₁ ++ (P.walkVerticesFrom w p₂).tail).Nodup := by
      simpa [hsplitVertices] using hnodup
    have hdisj :
        List.Disjoint (P.walkVerticesFrom P.s p₁) ((P.walkVerticesFrom w p₂).tail) :=
      List.disjoint_of_nodup_append happendNodup
    exact fun hwTail ↦ (List.disjoint_left.1 hdisj hw_mem_prefix hwTail)
  have hcTailNodup : (P.walkVerticesFrom w c).tail.Nodup := by
    have hvertices_c :
        P.walkVerticesFrom w c = P.walkVerticesFrom w p₂ ++ [w] := by
      -- The closing one-arc walk contributes the repeated basepoint as the final visited vertex.
      have happ := walkVerticesFrom_append P hp₂ hsingle
      simpa [c, ShortestPathLinearProgram.walkVerticesFrom, w, htail] using happ
    have htail_append :
        (P.walkVerticesFrom w c).tail = (P.walkVerticesFrom w p₂).tail ++ [w] := by
      -- Since `P.walkVerticesFrom w p₂` always starts with `w`, taking the tail removes only that
      -- first visit.
      cases p₂ with
      | nil =>
          simp [hvertices_c, ShortestPathLinearProgram.walkVerticesFrom, c, w]
      | cons b p₂ =>
          simp [hvertices_c, ShortestPathLinearProgram.walkVerticesFrom]
    have hdisjTail : List.Disjoint (P.walkVerticesFrom w p₂).tail [w] := by
      refine List.disjoint_left.2 ?_
      intro x hx hxw
      simp at hxw
      subst hxw
      exact hw_not_mem_suffixTail hx
    have hnodupTailAppend :
        ((P.walkVerticesFrom w p₂).tail ++ [w]).Nodup :=
      List.Nodup.append htailNodup (by simp) hdisjTail
    simpa [htail_append] using hnodupTailAppend
  refine ⟨c, ?_, ?_⟩
  · refine ⟨by simp [c], ?_⟩
    refine ⟨w, hwalkc, hcTailNodup⟩
  · intro b hb
    have hbList : b ∈ c := (List.mem_toFinset.mp hb)
    change b ∈ p₂ ++ [a] at hbList
    rcases List.mem_append.mp hbList with hb₂ | hbA
    · exact hposp b (by simpa using List.mem_append.mpr (Or.inr hb₂))
    · have hbEq : b = a := by simpa using hbA
      subst hbEq
      exact hposa

open scoped Classical in
/-- Every feasible unit flow contains either a positive directed circuit
or a positive simple `s,t`-path in its support. -/
private theorem positiveSupportPathOrCircuit
    (P : ShortestPathLinearProgram V A) {y : A → ℝ}
    (hy : P.IsFeasible y) :
    (∃ c : List A, P.IsCircuit c ∧ ∀ a ∈ c.toFinset, 0 < y a) ∨
      ∃ p : List A, P.IsStPath p ∧ ∀ a ∈ p.toFinset, 0 < y a := by
  classical
  rcases exists_positive_outgoing_arc_at_source P hy with ⟨a₀, ha₀out, hya₀⟩
  have htail₀ : P.tail a₀ = P.s := by
    simpa [NetworkFlow.mem_outgoingArcs_iff] using ha₀out
  by_cases hloop : P.head a₀ = P.s
  · left
    refine ⟨[a₀], ?_, ?_⟩
    · refine ⟨by simp, ?_⟩
      refine ⟨P.s, ?_, ?_⟩
      · exact ⟨htail₀, hloop⟩
      · simp [ShortestPathLinearProgram.walkVerticesFrom, hloop]
    · intro b hb
      have hb' : b = a₀ := by simpa using hb
      simpa [hb'] using hya₀
  · let S : Set (List A) :=
      {p | ∃ u, P.IsDirectedWalkFromTo P.s u p ∧
          (P.walkVerticesFrom P.s p).Nodup ∧
          ∀ b ∈ p.toFinset, 0 < y b}
    have hSfinite : S.Finite := by
      refine (List.finite_length_le A (relevantVertices P).card).subset ?_
      intro p hpS
      rcases hpS with ⟨u, hwalk, hnodup, _⟩
      have hverts_card :
          (P.walkVerticesFrom P.s p).length ≤ (relevantVertices P).card :=
        walkVerticesFrom_length_le_relevantVertices_card P (by simp [relevantVertices]) hwalk
          hnodup
      have hverts_len :
          (P.walkVerticesFrom P.s p).length = p.length + 1 :=
        walkVerticesFrom_length P P.s p
      have hsucc : p.length + 1 ≤ (relevantVertices P).card := by
        simpa [hverts_len] using hverts_card
      exact Nat.le_trans (Nat.le_succ p.length) hsucc
    have ha₀_in_S : [a₀] ∈ S := by
      refine ⟨P.head a₀, ?_, ?_, ?_⟩
      · refine ⟨htail₀, rfl⟩
      · -- The initial positive arc is simple because it does not return to the source.
        simpa [ShortestPathLinearProgram.walkVerticesFrom] using
          (List.nodup_cons.2
            ⟨by simpa [List.mem_singleton, eq_comm] using hloop, List.nodup_singleton _⟩)
      · intro b hb
        have hb' : b = a₀ := by simpa using hb
        simpa [hb'] using hya₀
    have hSnonempty : S.Nonempty := ⟨[a₀], ha₀_in_S⟩
    rcases Set.exists_max_image S List.length hSfinite hSnonempty with ⟨p, hpS, hpmax⟩
    rcases hpS with ⟨u, hwalk, hnodup, hpos⟩
    by_cases hut : u = P.t
    · right
      refine ⟨p, ?_, hpos⟩
      exact ⟨by simpa only [ShortestPathLinearProgram.IsStWalk, hut] using hwalk, hnodup⟩
    · have hp_nonempty : p ≠ [] := by
        have hmax₀ := hpmax [a₀] ha₀_in_S
        intro hpnil
        simpa [hpnil] using hmax₀
      have hus : u ≠ P.s :=
        directedWalk_endpoint_ne_start_of_verticesNodup P hwalk hp_nonempty hnodup
      have hin :
          ∃ a ∈ NetworkFlow.incomingArcs P.head u, 0 < y a :=
        exists_positive_incoming_arc_at_walkEndpoint P hwalk hp_nonempty hpos
      rcases exists_positive_outgoing_arc_of_positive_incoming P hy hus hut hin with
        ⟨a, haout, hya⟩
      have htail : P.tail a = u := by
        simpa [NetworkFlow.mem_outgoingArcs_iff] using haout
      by_cases hvisited : P.head a ∈ P.walkVerticesFrom P.s p
      · left
        exact positiveWalkRepeatedVertex_yieldsCircuitSuffix P hwalk hnodup hpos htail hya
          hvisited
      · have hsingle : P.IsDirectedWalkFromTo u (P.head a) [a] := by
          refine ⟨htail, rfl⟩
        have hwalk' : P.IsDirectedWalkFromTo P.s (P.head a) (p ++ [a]) := by
          exact directedWalk_append P hwalk hsingle
        have hvertices' :
            P.walkVerticesFrom P.s (p ++ [a]) =
              P.walkVerticesFrom P.s p ++ [P.head a] := by
          have happ := walkVerticesFrom_append P hwalk hsingle
          simpa [ShortestPathLinearProgram.walkVerticesFrom, htail] using happ
        have hnodup' : (P.walkVerticesFrom P.s (p ++ [a])).Nodup := by
          rw [hvertices']
          refine List.Nodup.append hnodup (by simp) ?_
          refine List.disjoint_left.2 ?_
          intro x hx hxlast
          simp at hxlast
          subst hxlast
          exact hvisited hx
        have hpos' : ∀ b ∈ (p ++ [a]).toFinset, 0 < y b := by
          intro b hb
          have hb' : b ∈ p ++ [a] := List.mem_toFinset.mp hb
          rcases List.mem_append.mp hb' with hb | hb
          · exact hpos b (by simpa using hb)
          · have hbEq : b = a := by simpa using hb
            subst hbEq
            exact hya
        have hpS' : p ++ [a] ∈ S := by
          exact ⟨P.head a, hwalk', hnodup', hpos'⟩
        have hle := hpmax (p ++ [a]) hpS'
        exact False.elim (Nat.not_succ_le_self p.length (by simpa using hle))

/-- In a nonnegative circulation, a positive incoming arc at a vertex
forces a positive outgoing arc there as well. -/
private theorem exists_positive_outgoing_arc_of_positive_incoming_circulation
    (P : ShortestPathLinearProgram V A) {z : A → ℝ}
    (hz : NetworkFlow.IsCirculation P.tail P.head z) {v : V}
    (hin : ∃ a ∈ NetworkFlow.incomingArcs P.head v, 0 < z a) :
    ∃ a ∈ NetworkFlow.outgoingArcs P.tail v, 0 < z a := by
  classical
  have hin_pos :
      0 < NetworkFlow.incoming P.head z v :=
    incomingFlow_pos_of_exists_positive_arc P hz.nonneg hin
  have hout_pos :
      0 < NetworkFlow.outgoing P.tail z v := by
    -- A circulation has equal incoming and outgoing flow at every vertex.
    rw [← hz.flow_conservation v]
    exact hin_pos
  exact exists_positive_outgoing_arc_of_outgoingFlow_pos P hz.nonneg hout_pos

open scoped Classical in
/-- Every nonzero nonnegative circulation contains a positive directed
circuit in its support. -/
private theorem positiveSupportCircuit_of_circulation
    (P : ShortestPathLinearProgram V A) {z : A → ℝ}
    (hz : NetworkFlow.IsCirculation P.tail P.head z)
    (hpos : ∃ a, 0 < z a) :
    ∃ c : List A, P.IsCircuit c ∧ ∀ a ∈ c.toFinset, 0 < z a := by
  classical
  rcases hpos with ⟨a₀, hza₀⟩
  let P₀ : ShortestPathLinearProgram V A :=
    { tail := P.tail
      head := P.head
      s := P.tail a₀
      t := P.t
      length := P.length }
  have hwalkEq :
      ∀ {u v : V} {p : List A},
        P₀.IsDirectedWalkFromTo u v p ↔ P.IsDirectedWalkFromTo u v p := by
    intro u v p
    induction p generalizing u with
    | nil =>
        simp [ShortestPathLinearProgram.IsDirectedWalkFromTo]
    | cons a p ih =>
        simp [ShortestPathLinearProgram.IsDirectedWalkFromTo, ih, P₀]
  have hverticesEq :
      ∀ (u : V) (p : List A), P₀.walkVerticesFrom u p = P.walkVerticesFrom u p := by
    intro u p
    induction p generalizing u with
    | nil =>
        simp [ShortestPathLinearProgram.walkVerticesFrom]
    | cons a p ih =>
        simp [ShortestPathLinearProgram.walkVerticesFrom, ih, P₀]
  by_cases hloop : P.head a₀ = P.tail a₀
  · refine ⟨[a₀], ?_, ?_⟩
    · refine ⟨by simp, ?_⟩
      refine ⟨P.tail a₀, ?_, ?_⟩
      · exact ⟨rfl, by simpa [ShortestPathLinearProgram.IsDirectedWalkFromTo, hloop]⟩
      · simp [ShortestPathLinearProgram.walkVerticesFrom, hloop]
    · intro a ha
      have ha' : a = a₀ := by simpa using ha
      simpa [ha'] using hza₀
  · let S : Set (List A) :=
      {p | ∃ u, P₀.IsDirectedWalkFromTo P₀.s u p ∧
          (P₀.walkVerticesFrom P₀.s p).Nodup ∧
          ∀ b ∈ p.toFinset, 0 < z b}
    have hSfinite : S.Finite := by
      refine (List.finite_length_le A (relevantVertices P₀).card).subset ?_
      intro p hpS
      rcases hpS with ⟨u, hwalk, hnodup, _⟩
      have hverts_card :
          (P₀.walkVerticesFrom P₀.s p).length ≤ (relevantVertices P₀).card :=
        walkVerticesFrom_length_le_relevantVertices_card P₀
          (by
            -- The circulation-based auxiliary program starts at the tail of the initial positive
            -- arc, which is one of the global arc endpoints.
            exact tail_mem_relevantVertices P₀ a₀)
          hwalk hnodup
      have hverts_len :
          (P₀.walkVerticesFrom P₀.s p).length = p.length + 1 :=
        walkVerticesFrom_length P₀ P₀.s p
      have hsucc : p.length + 1 ≤ (relevantVertices P₀).card := by
        simpa [hverts_len] using hverts_card
      exact Nat.le_trans (Nat.le_succ p.length) hsucc
    have ha₀_in_S : [a₀] ∈ S := by
      refine ⟨P.head a₀, ?_, ?_, ?_⟩
      · exact ⟨rfl, rfl⟩
      · -- The initial positive arc is simple because it does not return to its tail vertex.
        simpa [ShortestPathLinearProgram.walkVerticesFrom] using
          (List.nodup_cons.2
            ⟨by simpa [List.mem_singleton, eq_comm] using hloop, List.nodup_singleton _⟩)
      · intro b hb
        have hb' : b = a₀ := by simpa using hb
        simpa [hb'] using hza₀
    have hSnonempty : S.Nonempty := ⟨[a₀], ha₀_in_S⟩
    rcases Set.exists_max_image S List.length hSfinite hSnonempty with ⟨p, hpS, hpmax⟩
    rcases hpS with ⟨u, hwalk, hnodup, hposp⟩
    have hp_nonempty : p ≠ [] := by
      have hmax₀ := hpmax [a₀] ha₀_in_S
      intro hpnil
      simpa [hpnil] using hmax₀
    have hin :
        ∃ a ∈ NetworkFlow.incomingArcs P₀.head u, 0 < z a :=
      exists_positive_incoming_arc_at_walkEndpoint P₀ hwalk hp_nonempty hposp
    rcases exists_positive_outgoing_arc_of_positive_incoming_circulation P hz hin with
      ⟨a, haout, hza⟩
    have htail : P₀.tail a = u := by
      simpa [NetworkFlow.mem_outgoingArcs_iff] using haout
    by_cases hvisited : P₀.head a ∈ P₀.walkVerticesFrom P₀.s p
    · have hcycle :=
        positiveWalkRepeatedVertex_yieldsCircuitSuffix P₀ hwalk hnodup hposp htail hza hvisited
      rcases hcycle with ⟨c, hcircuit, hcpos⟩
      refine ⟨c, ?_, hcpos⟩
      rcases hcircuit with ⟨hcne, v, hwalkc, hnodupc⟩
      refine ⟨hcne, v, ?_, ?_⟩
      · exact (hwalkEq.mp hwalkc)
      · simpa [hverticesEq v c] using hnodupc
    · have hsingle : P₀.IsDirectedWalkFromTo u (P₀.head a) [a] := by
        exact ⟨htail, rfl⟩
      have hwalk' : P₀.IsDirectedWalkFromTo P₀.s (P₀.head a) (p ++ [a]) := by
        exact directedWalk_append P₀ hwalk hsingle
      have hvertices' :
          P₀.walkVerticesFrom P₀.s (p ++ [a]) =
            P₀.walkVerticesFrom P₀.s p ++ [P₀.head a] := by
        have happ := walkVerticesFrom_append P₀ hwalk hsingle
        simpa [ShortestPathLinearProgram.walkVerticesFrom, htail] using happ
      have hnodup' : (P₀.walkVerticesFrom P₀.s (p ++ [a])).Nodup := by
        rw [hvertices']
        refine List.Nodup.append hnodup (by simp) ?_
        refine List.disjoint_left.2 ?_
        intro x hx hxlast
        have hxhead : x = P₀.head a := by simpa using hxlast
        subst hxhead
        exact hvisited hx
      have hpos' : ∀ b ∈ (p ++ [a]).toFinset, 0 < z b := by
        intro b hb
        have hb' : b ∈ p ++ [a] := List.mem_toFinset.mp hb
        rcases List.mem_append.mp hb' with hb | hb
        · exact hposp b (by simpa using hb)
        · have hbEq : b = a := by simpa using hb
          subst hbEq
          exact hza
      have hpS' : p ++ [a] ∈ S := by
        exact ⟨P₀.head a, hwalk', hnodup', hpos'⟩
      have hle := hpmax (p ++ [a]) hpS'
      exact False.elim (Nat.not_succ_le_self p.length (by simpa using hle))

open scoped Classical in
/-- The multiplicity vector of a walk with no repeated arcs is the
characteristic vector of its support set. -/
private theorem walkArcVector_eq_characteristic_of_nodup :
    ∀ {p : List A}, p.Nodup → walkArcVector p = NetworkFlow.circuitCharacteristicVector p.toFinset
  | [], hnodup => by
      ext a
      simp [walkArcVector, NetworkFlow.circuitCharacteristicVector_apply]
  | b :: p, hnodup => by
      rcases List.nodup_cons.mp hnodup with ⟨hb_not_mem, hpNodup⟩
      have ih := walkArcVector_eq_characteristic_of_nodup hpNodup
      ext a
      -- Compare the recursive multiplicity formula with membership in the deduplicated support.
      by_cases ha : a = b
      · subst ha
        have ihb : walkArcVector p a = 0 := by
          simpa [NetworkFlow.circuitCharacteristicVector_apply, hb_not_mem] using congrFun ih a
        simp [walkArcVector, NetworkFlow.circuitCharacteristicVector_apply, hb_not_mem, ihb]
      · simp [walkArcVector, NetworkFlow.circuitCharacteristicVector_apply, ha, ih]

open scoped Classical in
/-- When `s ≠ t`, the characteristic vector of an `s,t`-path is a
feasible unit flow, and its objective is the path length. -/
theorem ShortestPathLinearProgram.stPathCharacteristic_spec
    (P : ShortestPathLinearProgram V A) {p : List A}
    (hst : P.s ≠ P.t) (hp : P.IsStPath p) :
    P.IsFeasible (NetworkFlow.circuitCharacteristicVector p.toFinset) ∧
      P.objective (NetworkFlow.circuitCharacteristicVector p.toFinset) = P.pathLength p := by
  classical
  have hwalkFeasible : P.IsFeasible (walkArcVector p) := by
    refine ⟨?_, ?_⟩
    · refine
        { nonneg := ?_
          conservation := ?_ }
      · intro a
        -- Walk multiplicities are coordinatewise nonnegative.
        exact walkArcVector_nonneg p a
      · intro v hvs hvt
        -- Away from source and sink, the walk has zero endpoint imbalance.
        have hbalance := directedWalk_balance P hp.1 v
        exact sub_eq_zero.mp (by simpa only [NetworkFlow.incoming, NetworkFlow.outgoing, ite_eq_right hvs, ite_eq_right hvt, sub_self] using hbalance)
    · have hsourceBalance := directedWalk_balance P hp.1 P.s
      -- Evaluating the walk imbalance at the source yields unit `s,t`-flow value.
      unfold NetworkFlow.stFlowValue
      have hsource :
          NetworkFlow.incoming P.head (walkArcVector p) P.s -
            NetworkFlow.outgoing P.tail (walkArcVector p) P.s = -1 := by
        simpa [hst] using hsourceBalance
      linarith
  have hnodupArcs :
      p.Nodup :=
    directedWalk_nodup_of_verticesNodup P hp.1 hp.2
  have hcharacteristic :
      walkArcVector p = NetworkFlow.circuitCharacteristicVector p.toFinset :=
    walkArcVector_eq_characteristic_of_nodup hnodupArcs
  constructor
  · -- Replace the walk multiplicity vector by the path support indicator.
    simpa [hcharacteristic] using hwalkFeasible
  · -- The objective identity follows from the same support-indicator rewrite.
    simpa [hcharacteristic] using objective_walkArcVector_eq_pathLength (P := P) p

open scoped Classical in
/-- Once an optimal feasible flow is already known to be the
characteristic vector of an `s,t`-path, optimality immediately upgrades that path to a shortest
`s,t`-path. -/
private theorem isShortestStPath_of_optimal_characteristic
    (P : ShortestPathLinearProgram V A) {x : A → ℝ} {p : List A}
    (hx : P.IsOptimalSolution x)
    (hp : P.IsStPath p)
    (hxeq : x = NetworkFlow.circuitCharacteristicVector p.toFinset) :
    P.IsShortestStPath p := by
  classical
  have hst : P.s ≠ P.t :=
    ShortestPathLinearProgram.IsFeasible.source_ne_sink (P := P) (x := x) hx.1
  refine ⟨hp, ?_⟩
  intro q hq
  have hpSpec := ShortestPathLinearProgram.stPathCharacteristic_spec P hst hp
  have hqSpec := ShortestPathLinearProgram.stPathCharacteristic_spec P hst hq
  -- Compare the path indicator of `p` against every competing feasible path indicator.
  have hopt := hx.2 (NetworkFlow.circuitCharacteristicVector q.toFinset) hqSpec.1
  rw [hxeq, hpSpec.2, hqSpec.2] at hopt
  exact hopt

/-- The walk multiplicity vector of a directed circuit is a nonnegative
circulation. This packages the balance algebra needed when peeling a positive circuit from a
circulation or feasible flow. -/
private theorem walkArcVector_isCirculation_of_circuit
    (P : ShortestPathLinearProgram V A) {c : List A}
    (hc : P.IsCircuit c) :
    NetworkFlow.IsCirculation P.tail P.head (walkArcVector c) := by
  classical
  rcases hc with ⟨_, v, hwalk, _⟩
  refine
    { flow_conservation := ?_
      nonneg := ?_ }
  · intro w
    -- A closed walk has zero endpoint imbalance at every vertex.
    have hbalance := directedWalk_balance P hwalk w
    exact sub_eq_zero.mp (by simpa only [NetworkFlow.incoming, NetworkFlow.outgoing, sub_self] using hbalance)
  · intro a
    -- Walk multiplicities are coordinatewise nonnegative.
    exact walkArcVector_nonneg c a

open scoped Classical in
/-- Subtracting the characteristic vector of an `s,t`-path from a
dominating feasible unit flow leaves a nonnegative circulation. This is the exact `μ = 1`
residual used in the path-peeling comparison argument. -/
private theorem feasibleResidual_isCirculation_of_stPathSub
    (P : ShortestPathLinearProgram V A) {y : A → ℝ} {p : List A}
    (hy : P.IsFeasible y)
    (hp : P.IsStPath p)
    (hdom : NetworkFlow.circuitCharacteristicVector p.toFinset ≤ y) :
    NetworkFlow.IsCirculation P.tail P.head (y - NetworkFlow.circuitCharacteristicVector p.toFinset) := by
  classical
  have hst : P.s ≠ P.t :=
    ShortestPathLinearProgram.IsFeasible.source_ne_sink (P := P) (x := y) hy
  have hpSpec := ShortestPathLinearProgram.stPathCharacteristic_spec P hst hp
  rcases hy with ⟨hyFlow, hyValue⟩
  rcases hpSpec.1 with ⟨hpFlow, hpValue⟩
  refine
    { flow_conservation := ?_
      nonneg := ?_ }
  · intro v
    by_cases hvs : v = P.s
    · subst hvs
      -- The source imbalance of both unit flows is `-1`, so their difference is balanced.
      have hySource :
          NetworkFlow.incoming P.head y P.s - NetworkFlow.outgoing P.tail y P.s = -1 := by
        unfold NetworkFlow.stFlowValue at hyValue
        linarith
      have hpSource :
          NetworkFlow.incoming P.head (NetworkFlow.circuitCharacteristicVector p.toFinset) P.s -
            NetworkFlow.outgoing P.tail (NetworkFlow.circuitCharacteristicVector p.toFinset) P.s = -1 := by
        unfold NetworkFlow.stFlowValue at hpValue
        linarith
      calc
        NetworkFlow.incoming P.head (y - NetworkFlow.circuitCharacteristicVector p.toFinset) P.s
            = NetworkFlow.incoming P.head y P.s -
                NetworkFlow.incoming P.head (NetworkFlow.circuitCharacteristicVector p.toFinset) P.s := by
                  simp [NetworkFlow.incoming_def, Finset.sum_sub_distrib]
        _ = NetworkFlow.outgoing P.tail y P.s -
              NetworkFlow.outgoing P.tail (NetworkFlow.circuitCharacteristicVector p.toFinset) P.s := by
                linarith
        _ = NetworkFlow.outgoing P.tail (y - NetworkFlow.circuitCharacteristicVector p.toFinset) P.s := by
              simp [NetworkFlow.outgoing_def, Finset.sum_sub_distrib]
    · by_cases hvt : v = P.t
      · subst hvt
        -- The sink imbalance of both unit flows is `+1`, so their difference is balanced.
        have hySink :
            NetworkFlow.incoming P.head y P.t - NetworkFlow.outgoing P.tail y P.t = 1 := by
          simpa [hyValue] using (NetworkFlow.stFlowValue_eq_sinkBalance hyFlow).symm
        have hpSink :
            NetworkFlow.incoming P.head (NetworkFlow.circuitCharacteristicVector p.toFinset) P.t -
              NetworkFlow.outgoing P.tail (NetworkFlow.circuitCharacteristicVector p.toFinset) P.t = 1 := by
          simpa [hpValue] using (NetworkFlow.stFlowValue_eq_sinkBalance hpFlow).symm
        calc
          NetworkFlow.incoming P.head (y - NetworkFlow.circuitCharacteristicVector p.toFinset) P.t
              = NetworkFlow.incoming P.head y P.t -
                  NetworkFlow.incoming P.head (NetworkFlow.circuitCharacteristicVector p.toFinset) P.t := by
                    simp [NetworkFlow.incoming_def, Finset.sum_sub_distrib]
          _ = NetworkFlow.outgoing P.tail y P.t -
                NetworkFlow.outgoing P.tail (NetworkFlow.circuitCharacteristicVector p.toFinset) P.t := by
                  linarith
          _ = NetworkFlow.outgoing P.tail (y - NetworkFlow.circuitCharacteristicVector p.toFinset) P.t := by
                simp [NetworkFlow.outgoing_def, Finset.sum_sub_distrib]
      · -- Away from source and sink, both summands satisfy the same conservation law.
        calc
          NetworkFlow.incoming P.head (y - NetworkFlow.circuitCharacteristicVector p.toFinset) v
              = NetworkFlow.incoming P.head y v -
                  NetworkFlow.incoming P.head (NetworkFlow.circuitCharacteristicVector p.toFinset) v := by
                    simp [NetworkFlow.incoming_def, Finset.sum_sub_distrib]
          _ = NetworkFlow.outgoing P.tail y v -
                NetworkFlow.outgoing P.tail (NetworkFlow.circuitCharacteristicVector p.toFinset) v := by
                  rw [hyFlow.conservation v hvs hvt, hpFlow.conservation v hvs hvt]
          _ = NetworkFlow.outgoing P.tail (y - NetworkFlow.circuitCharacteristicVector p.toFinset) v := by
                simp [NetworkFlow.outgoing_def, Finset.sum_sub_distrib]
  · intro a
    -- The domination hypothesis gives the residual nonnegativity coordinatewise.
    exact sub_nonneg.mpr (hdom a)

/-- The positive-support arcs of an arc vector. -/
private noncomputable def positiveSupport (x : A → ℝ) : Finset A :=
  Finset.univ.filter fun a ↦ 0 < x a

open scoped Classical in
/-- Subtracting a bounded nonnegative multiple of a circuit indicator from
a circulation preserves the circulation constraints. -/
private theorem circulationSub_smul_walkArcVector_of_circuit
    (P : ShortestPathLinearProgram V A) {z : A → ℝ} {c : List A}
    (hz : NetworkFlow.IsCirculation P.tail P.head z)
    (hc : P.IsCircuit c)
    {μ : ℝ} (hμnonneg : 0 ≤ μ)
    (hbound : ∀ a ∈ c.toFinset, μ ≤ z a) :
    NetworkFlow.IsCirculation P.tail P.head (z - μ • walkArcVector c) := by
  classical
  have hcirculation := walkArcVector_isCirculation_of_circuit P hc
  rcases hc with ⟨_, v, hwalk, htailNodup⟩
  have hnodupArcs : c.Nodup := by
    apply List.Nodup.of_map P.head
    simpa [walkVerticesFrom_tail_eq_map_head P v c] using htailNodup
  have hwalkVector :
      walkArcVector c = NetworkFlow.circuitCharacteristicVector c.toFinset :=
    walkArcVector_eq_characteristic_of_nodup hnodupArcs
  refine
    { flow_conservation := ?_
      nonneg := ?_ }
  · intro w
    -- Subtracting a circulation preserves every vertex-balance equation.
    calc
      NetworkFlow.incoming P.head (z - μ • walkArcVector c) w
          = NetworkFlow.incoming P.head z w -
              NetworkFlow.incoming P.head (μ • walkArcVector c) w := by
                rw [incomingFlow_sub]
      _ = NetworkFlow.incoming P.head z w -
            μ * NetworkFlow.incoming P.head (walkArcVector c) w := by
              rw [incomingFlow_smul]
      _ = NetworkFlow.outgoing P.tail z w -
            μ * NetworkFlow.outgoing P.tail (walkArcVector c) w := by
              rw [hz.flow_conservation w, hcirculation.flow_conservation w]
      _ = NetworkFlow.outgoing P.tail z w -
            NetworkFlow.outgoing P.tail (μ • walkArcVector c) w := by
              rw [outgoingFlow_smul]
      _ = NetworkFlow.outgoing P.tail (z - μ • walkArcVector c) w := by
            rw [outgoingFlow_sub]
  · intro a
    by_cases ha : a ∈ c.toFinset
    · -- On the circuit support, the coefficient bound on `μ` keeps the residual nonnegative.
      have hza : μ ≤ z a := hbound a ha
      have hχ : walkArcVector c a = 1 := by
        simpa [hwalkVector, NetworkFlow.circuitCharacteristicVector_apply, ha] using rfl
      simp [Pi.smul_apply, hχ]
      exact hza
    · -- Away from the circuit support, the residual agrees with the original circulation.
      have hχ : walkArcVector c a = 0 := by
        simpa [hwalkVector, NetworkFlow.circuitCharacteristicVector_apply, ha] using rfl
      simpa [Pi.smul_apply, hχ] using hz.nonneg a

open scoped Classical in
/-- Subtracting a bounded nonnegative multiple of a supported circuit
preserves feasibility. -/
private theorem feasibleSub_smul_walkArcVector_of_circuit
    (P : ShortestPathLinearProgram V A) {y : A → ℝ} {c : List A}
    (hy : P.IsFeasible y)
    (hc : P.IsCircuit c)
    {μ : ℝ} (hμnonneg : 0 ≤ μ)
    (hbound : ∀ a ∈ c.toFinset, μ ≤ y a) :
    P.IsFeasible (y - μ • walkArcVector c) := by
  classical
  have hcirculation := walkArcVector_isCirculation_of_circuit P hc
  rcases hy with ⟨hyFlow, hyValue⟩
  have hcValue :
      NetworkFlow.stFlowValue P.tail P.head P.s (walkArcVector c) = 0 := by
    rcases hc with ⟨_, v, hwalk, _⟩
    have hbalance :
        NetworkFlow.incoming P.head (walkArcVector c) P.s -
          NetworkFlow.outgoing P.tail (walkArcVector c) P.s = 0 := by
      simpa using directedWalk_balance P hwalk P.s
    -- A circuit multiplicity vector is a circulation, so its `s,t`-flow value vanishes.
    unfold NetworkFlow.stFlowValue
    linarith
  rcases hc with ⟨_, v, hwalk, htailNodup⟩
  have hnodupArcs :
      c.Nodup := by
        apply List.Nodup.of_map P.head
        simpa [walkVerticesFrom_tail_eq_map_head P v c] using htailNodup
  have hwalkVector :
      walkArcVector c = NetworkFlow.circuitCharacteristicVector c.toFinset :=
    walkArcVector_eq_characteristic_of_nodup hnodupArcs
  refine ⟨?_, ?_⟩
  · refine
      { nonneg := ?_
        conservation := ?_ }
    · intro a
      by_cases ha : a ∈ c.toFinset
      · -- On the peeled circuit, the lower bound on `μ` keeps the residual nonnegative.
        have hya : μ ≤ y a := hbound a ha
        have hχ : walkArcVector c a = 1 := by
          simpa [hwalkVector, NetworkFlow.circuitCharacteristicVector_apply, ha] using rfl
        simp [Pi.smul_apply, hχ]
        exact hya
      · -- Away from the circuit support, the residual agrees with the original feasible flow.
        have hχ : walkArcVector c a = 0 := by
          simpa [hwalkVector, NetworkFlow.circuitCharacteristicVector_apply, ha] using rfl
        simpa [Pi.smul_apply, hχ] using hyFlow.nonneg a
    · intro v hvs hvt
      -- Subtracting a circulation preserves conservation away from source and sink.
      calc
        NetworkFlow.incoming P.head (y - μ • walkArcVector c) v
            = NetworkFlow.incoming P.head y v -
                NetworkFlow.incoming P.head (μ • walkArcVector c) v := by
                  rw [incomingFlow_sub]
        _ = NetworkFlow.incoming P.head y v -
              μ * NetworkFlow.incoming P.head (walkArcVector c) v := by
                rw [incomingFlow_smul]
        _ = NetworkFlow.outgoing P.tail y v -
              μ * NetworkFlow.outgoing P.tail (walkArcVector c) v := by
                rw [hyFlow.conservation v hvs hvt, hcirculation.flow_conservation v]
        _ = NetworkFlow.outgoing P.tail y v -
              NetworkFlow.outgoing P.tail (μ • walkArcVector c) v := by
                rw [outgoingFlow_smul]
        _ = NetworkFlow.outgoing P.tail (y - μ • walkArcVector c) v := by
              rw [outgoingFlow_sub]
  · -- The peeled circuit contributes zero `s,t`-flow value.
    calc
      NetworkFlow.stFlowValue P.tail P.head P.s (y - μ • walkArcVector c)
          = NetworkFlow.stFlowValue P.tail P.head P.s y -
              μ * NetworkFlow.stFlowValue P.tail P.head P.s (walkArcVector c) := by
                unfold NetworkFlow.stFlowValue
                rw [outgoingFlow_sub, outgoingFlow_smul, incomingFlow_sub, incomingFlow_smul]
                ring
      _ = 1 - μ * 0 := by rw [hyValue, hcValue]
      _ = 1 := by ring

open scoped Classical in
/-- Peeling a supported `s,t`-path and renormalizing by the remaining
flow value preserves feasibility when the peeled amount is strictly less than `1`. -/
private theorem normalizedResidual_isFeasible_of_stPathSub
    (P : ShortestPathLinearProgram V A) {y : A → ℝ} {p : List A}
    (hy : P.IsFeasible y)
    (hp : P.IsStPath p)
    {μ : ℝ}
    (hμnonneg : 0 ≤ μ)
    (hμlt : μ < 1)
    (hbound : ∀ a ∈ p.toFinset, μ ≤ y a) :
    P.IsFeasible ((1 / (1 - μ)) • (y - μ • NetworkFlow.circuitCharacteristicVector p.toFinset)) := by
  classical
  have hst : P.s ≠ P.t :=
    ShortestPathLinearProgram.IsFeasible.source_ne_sink (P := P) (x := y) hy
  have hpSpec := ShortestPathLinearProgram.stPathCharacteristic_spec P hst hp
  rcases hy with ⟨hyFlow, hyValue⟩
  rcases hpSpec.1 with ⟨hpFlow, hpValue⟩
  let r : A → ℝ := y - μ • NetworkFlow.circuitCharacteristicVector p.toFinset
  have hone_sub_pos : 0 < 1 - μ := by
    linarith
  have hone_sub_ne : 1 - μ ≠ 0 := ne_of_gt hone_sub_pos
  have hscale_nonneg : 0 ≤ 1 / (1 - μ) := by
    positivity
  have hrFlow : NetworkFlow.IsSTFlow P.tail P.head P.s P.t r := by
    refine
      { nonneg := ?_
        conservation := ?_ }
    · intro a
      by_cases ha : a ∈ p.toFinset
      · -- Along the peeled path, the coefficient bound keeps the unscaled residual nonnegative.
        have hχ : NetworkFlow.circuitCharacteristicVector p.toFinset a = 1 := by
          simp [NetworkFlow.circuitCharacteristicVector_apply, ha]
        dsimp [r]
        simp [Pi.smul_apply, hχ]
        linarith [hbound a ha]
      · -- Away from the path support, the residual agrees with the original feasible flow.
        have hχ : NetworkFlow.circuitCharacteristicVector p.toFinset a = 0 := by
          simp [NetworkFlow.circuitCharacteristicVector_apply, ha]
        dsimp [r]
        simpa [Pi.smul_apply, hχ] using hyFlow.nonneg a
    · intro v hvs hvt
      -- Both the feasible flow and the peeled path indicator satisfy the same internal balance
      -- equations, so their difference does as well.
      dsimp [r]
      calc
        NetworkFlow.incoming P.head (y - μ • NetworkFlow.circuitCharacteristicVector p.toFinset) v
            = NetworkFlow.incoming P.head y v -
                NetworkFlow.incoming P.head (μ • NetworkFlow.circuitCharacteristicVector p.toFinset) v := by
                  rw [incomingFlow_sub]
        _ = NetworkFlow.incoming P.head y v -
              μ * NetworkFlow.incoming P.head (NetworkFlow.circuitCharacteristicVector p.toFinset) v := by
                rw [incomingFlow_smul]
        _ = NetworkFlow.outgoing P.tail y v -
              μ * NetworkFlow.outgoing P.tail (NetworkFlow.circuitCharacteristicVector p.toFinset) v := by
                rw [hyFlow.conservation v hvs hvt, hpFlow.conservation v hvs hvt]
        _ = NetworkFlow.outgoing P.tail y v -
              NetworkFlow.outgoing P.tail (μ • NetworkFlow.circuitCharacteristicVector p.toFinset) v := by
                rw [outgoingFlow_smul]
        _ = NetworkFlow.outgoing P.tail (y - μ • NetworkFlow.circuitCharacteristicVector p.toFinset) v := by
              rw [outgoingFlow_sub]
  have hrValue :
      NetworkFlow.stFlowValue P.tail P.head P.s r = 1 - μ := by
    -- The unscaled residual has value `1 - μ`.
    dsimp [r]
    calc
      NetworkFlow.stFlowValue P.tail P.head P.s
          (y - μ • NetworkFlow.circuitCharacteristicVector p.toFinset)
          = NetworkFlow.stFlowValue P.tail P.head P.s y -
              μ * NetworkFlow.stFlowValue P.tail P.head P.s
                (NetworkFlow.circuitCharacteristicVector p.toFinset) := by
                  unfold NetworkFlow.stFlowValue
                  rw [outgoingFlow_sub, outgoingFlow_smul, incomingFlow_sub, incomingFlow_smul]
                  ring
      _ = 1 - μ * 1 := by rw [hyValue, hpValue]
      _ = 1 - μ := by ring
  refine ⟨?_, ?_⟩
  · refine
      { nonneg := ?_
        conservation := ?_ }
    · intro a
      -- Scaling the nonnegative residual by a positive scalar keeps every coordinate nonnegative.
      simpa [Pi.smul_apply, r] using mul_nonneg hscale_nonneg (hrFlow.nonneg a)
    · intro v hvs hvt
      -- The normalized residual inherits conservation from the unscaled residual.
      calc
        NetworkFlow.incoming P.head ((1 / (1 - μ)) • r) v
            = (1 / (1 - μ)) * NetworkFlow.incoming P.head r v := by
                rw [incomingFlow_smul]
        _ = (1 / (1 - μ)) * NetworkFlow.outgoing P.tail r v := by
              rw [hrFlow.conservation v hvs hvt]
        _ = NetworkFlow.outgoing P.tail ((1 / (1 - μ)) • r) v := by
              rw [outgoingFlow_smul]
  · -- The normalization rescales the residual value `1 - μ` back to `1`.
    calc
      NetworkFlow.stFlowValue P.tail P.head P.s ((1 / (1 - μ)) • r)
          = (1 / (1 - μ)) * NetworkFlow.stFlowValue P.tail P.head P.s r := by
              unfold NetworkFlow.stFlowValue
              rw [outgoingFlow_smul, incomingFlow_smul]
              ring
      _ = (1 / (1 - μ)) * (1 - μ) := by rw [hrValue]
      _ = 1 := by
            field_simp [hone_sub_ne]

/-- Positive scaling does not change which arc coordinates are strictly
positive. -/
private theorem positiveSupport_smul_of_pos
    (x : A → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    positiveSupport (μ • x) = positiveSupport x := by
  classical
  ext a
  simp [positiveSupport, Pi.smul_apply, hμ, show (0 < μ * x a) ↔ 0 < x a by
    constructor <;> intro hx <;> nlinarith]

open scoped Classical in
/-- Peeling a minimum positive coefficient from a nodup walk strictly
shrinks the positive support. -/
private theorem positiveSupport_card_lt_of_sub_smul_walkArcVector
    {z : A → ℝ} {p : List A}
    (hpNodup : p.Nodup)
    {μ : ℝ}
    (hμpos : 0 < μ)
    (hbound : ∀ a ∈ p.toFinset, μ ≤ z a)
    (hzero : ∃ a ∈ p.toFinset, z a = μ) :
    (positiveSupport (z - μ • walkArcVector p)).card < (positiveSupport z).card := by
  classical
  have hwalk :
      walkArcVector p = NetworkFlow.circuitCharacteristicVector p.toFinset :=
    walkArcVector_eq_characteristic_of_nodup hpNodup
  have hsubset :
      positiveSupport (z - μ • walkArcVector p) ⊆ positiveSupport z := by
    intro a ha
    rw [positiveSupport] at ha ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    by_cases hmem : a ∈ p.toFinset
    · have hχ : walkArcVector p a = 1 := by
        simpa [hwalk, NetworkFlow.circuitCharacteristicVector_apply, hmem] using rfl
      have hza : 0 < z a := lt_of_lt_of_le hμpos (hbound a hmem)
      linarith [ha]
    · have hχ : walkArcVector p a = 0 := by
        simpa [hwalk, NetworkFlow.circuitCharacteristicVector_apply, hmem] using rfl
      simpa [Pi.smul_apply, hχ] using ha
  rcases hzero with ⟨a₀, ha₀, hza₀⟩
  have ha₀_old : a₀ ∈ positiveSupport z := by
    rw [positiveSupport]
    simp [hza₀, hμpos]
  have ha₀_new : a₀ ∉ positiveSupport (z - μ • walkArcVector p) := by
    rw [positiveSupport]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    have hχ : walkArcVector p a₀ = 1 := by
      simpa [hwalk, NetworkFlow.circuitCharacteristicVector_apply, ha₀] using rfl
    have hres : (z - μ • walkArcVector p) a₀ = 0 := by
      simp [Pi.sub_apply, Pi.smul_apply, hza₀, hχ]
    simpa [hres]
  have hssub :
      positiveSupport (z - μ • walkArcVector p) ⊂ positiveSupport z := by
    exact Finset.ssubset_iff_of_subset hsubset |>.2 ⟨a₀, ha₀_old, ha₀_new⟩
  exact Finset.card_lt_card hssub

/-- In a digraph without negative-length circuits, every nonnegative
circulation has nonnegative objective value. -/
private theorem nonnegativeCirculation_objective_nonneg
    (P : ShortestPathLinearProgram V A) {z : A → ℝ}
    (hz : NetworkFlow.IsCirculation P.tail P.head z)
    (hneg : P.HasNoNegativeLengthCircuit) :
    0 ≤ P.objective z := by
  classical
  have hmain :
      ∀ n, ∀ (w : A → ℝ),
        (positiveSupport w).card = n →
        NetworkFlow.IsCirculation P.tail P.head w →
        0 ≤ P.objective w := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih w hwcard hw
    by_cases hzero : (positiveSupport w).card = 0
    · have hwempty : positiveSupport w = ∅ := Finset.card_eq_zero.mp hzero
      have hwzero : w = 0 := by
        ext a
        have hnotpos : ¬ 0 < w a := by
          intro hwa
          have ha : a ∈ positiveSupport w := by
            rw [positiveSupport]
            simp [hwa]
          simpa [hwempty] using ha
        have hwle : w a ≤ 0 := by
          linarith
        exact le_antisymm hwle (hw.nonneg a)
      -- When no coordinate is positive, nonnegativity forces the circulation to vanish.
      simpa [hwzero, ShortestPathLinearProgram.objective]
    · have hpos : ∃ a, 0 < w a := by
        rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hzero) with ⟨a, ha⟩
        exact ⟨a, (Finset.mem_filter.mp ha).2⟩
      rcases positiveSupportCircuit_of_circulation P hw hpos with ⟨c, hc, hcpos⟩
      rcases hc with ⟨hcne, v, hwalk, htailNodup⟩
      have hcNodup : c.Nodup := by
        apply List.Nodup.of_map P.head
        simpa [walkVerticesFrom_tail_eq_map_head P v c] using htailNodup
      have hcToFinsetNonempty : c.toFinset.Nonempty := by
        rcases List.ne_nil_iff_exists_cons.mp hcne with ⟨a, p, rfl⟩
        exact ⟨a, by simp⟩
      rcases Finset.exists_min_image c.toFinset w hcToFinsetNonempty with
        ⟨a₀, ha₀, hmin⟩
      let μ : ℝ := w a₀
      have hμpos : 0 < μ := by
        simpa [μ] using hcpos a₀ ha₀
      have hbound : ∀ a ∈ c.toFinset, μ ≤ w a := by
        intro a ha
        simpa [μ] using hmin a ha
      let w' : A → ℝ := w - μ • walkArcVector c
      have hw' :
          NetworkFlow.IsCirculation P.tail P.head w' := by
        -- Peel the minimum supported circuit coefficient while keeping a circulation.
        simpa [w', μ] using
          circulationSub_smul_walkArcVector_of_circuit
            (P := P) (z := w) (c := c) hw ⟨hcne, v, hwalk, htailNodup⟩
            (le_of_lt hμpos) hbound
      have hcardlt :
          (positiveSupport w').card < n := by
        have hshrink :
            (positiveSupport w').card < (positiveSupport w).card := by
          simpa [w', μ] using
            positiveSupport_card_lt_of_sub_smul_walkArcVector
              (z := w) (p := c) hcNodup hμpos hbound ⟨a₀, ha₀, by simp [μ]⟩
        simpa [hwcard] using hshrink
      have hw'obj :
          0 ≤ P.objective w' := by
        exact ih (positiveSupport w').card hcardlt w' rfl hw'
      have hobj :
          P.objective w = P.objective w' + μ * P.pathLength c := by
        have hwEq : w' + μ • walkArcVector c = w := by
          ext a
          simp [w', Pi.add_apply, Pi.smul_apply]
        -- Reassemble the peeled circulation as residual plus the minimum circuit piece.
        calc
          P.objective w = P.objective (w' + μ • walkArcVector c) := by rw [hwEq]
          _ = P.objective w' + μ * P.pathLength c := by
                simpa [w'] using objective_add_smul_walkArcVector P w' μ c
      have hcobj : 0 ≤ μ * P.pathLength c := by
        exact mul_nonneg (le_of_lt hμpos) (hneg c ⟨hcne, v, hwalk, htailNodup⟩)
      linarith
  exact hmain (positiveSupport z).card z rfl hz

/-- Every feasible unit flow in a digraph without negative-length
circuits dominates the length of some `s,t`-path. -/
theorem ShortestPathLinearProgram.exists_stPath_le_objective
    (P : ShortestPathLinearProgram V A) {y : A → ℝ}
    (hy : P.IsFeasible y)
    (hneg : P.HasNoNegativeLengthCircuit) :
    ∃ p : List A, P.IsStPath p ∧ P.pathLength p ≤ P.objective y := by
  classical
  have hst : P.s ≠ P.t :=
    ShortestPathLinearProgram.IsFeasible.source_ne_sink (P := P) (x := y) hy
  have hmain :
      ∀ n, ∀ (w : A → ℝ),
        (positiveSupport w).card = n →
        P.IsFeasible w →
        ∃ p : List A, P.IsStPath p ∧ P.pathLength p ≤ P.objective w := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih w hwcard hw
    rcases positiveSupportPathOrCircuit P hw with hcir | hpath
    · rcases hcir with ⟨c, hc, hcpos⟩
      rcases hc with ⟨hcne, v, hwalk, htailNodup⟩
      have hcNodup : c.Nodup := by
        apply List.Nodup.of_map P.head
        simpa [walkVerticesFrom_tail_eq_map_head P v c] using htailNodup
      have hcToFinsetNonempty : c.toFinset.Nonempty := by
        rcases List.ne_nil_iff_exists_cons.mp hcne with ⟨a, p, rfl⟩
        exact ⟨a, by simp⟩
      rcases Finset.exists_min_image c.toFinset w hcToFinsetNonempty with
        ⟨a₀, ha₀, hmin⟩
      let μ : ℝ := w a₀
      have hμpos : 0 < μ := by
        simpa [μ] using hcpos a₀ ha₀
      have hbound : ∀ a ∈ c.toFinset, μ ≤ w a := by
        intro a ha
        simpa [μ] using hmin a ha
      let w' : A → ℝ := w - μ • walkArcVector c
      have hw' : P.IsFeasible w' := by
        -- Peeling a supported circuit preserves feasibility.
        simpa [w', μ] using
          feasibleSub_smul_walkArcVector_of_circuit
            (P := P) (y := w) (c := c) hw ⟨hcne, v, hwalk, htailNodup⟩
            (le_of_lt hμpos) hbound
      have hcardlt :
          (positiveSupport w').card < n := by
        have hshrink :
            (positiveSupport w').card < (positiveSupport w).card := by
          simpa [w', μ] using
            positiveSupport_card_lt_of_sub_smul_walkArcVector
              (z := w) (p := c) hcNodup hμpos hbound ⟨a₀, ha₀, by simp [μ]⟩
        simpa [hwcard] using hshrink
      rcases ih (positiveSupport w').card hcardlt w' rfl hw' with ⟨p, hp, hple⟩
      have hobj :
          P.objective w = P.objective w' + μ * P.pathLength c := by
        have hwEq : w' + μ • walkArcVector c = w := by
          ext a
          simp [w', Pi.add_apply, Pi.smul_apply]
        -- Reassemble the feasible flow from the peeled residual and the circuit contribution.
        calc
          P.objective w = P.objective (w' + μ • walkArcVector c) := by rw [hwEq]
          _ = P.objective w' + μ * P.pathLength c := by
                simpa [w'] using objective_add_smul_walkArcVector P w' μ c
      have hcobj : 0 ≤ μ * P.pathLength c := by
        exact mul_nonneg (le_of_lt hμpos) (hneg c ⟨hcne, v, hwalk, htailNodup⟩)
      refine ⟨p, hp, ?_⟩
      linarith
    · rcases hpath with ⟨p, hp, hposp⟩
      have hpNodup : p.Nodup :=
        directedWalk_nodup_of_verticesNodup P hp.1 hp.2
      have hpne : p ≠ [] := by
        intro hnil
        have : P.s = P.t := by
          simpa [ShortestPathLinearProgram.IsStPath, ShortestPathLinearProgram.IsStWalk,
            ShortestPathLinearProgram.IsDirectedWalkFromTo, hnil] using hp.1
        exact hst this
      have hpToFinsetNonempty : p.toFinset.Nonempty := by
        rcases List.ne_nil_iff_exists_cons.mp hpne with ⟨a, q, rfl⟩
        exact ⟨a, by simp⟩
      rcases Finset.exists_min_image p.toFinset w hpToFinsetNonempty with
        ⟨a₀, ha₀, hmin⟩
      let μ : ℝ := min (1 : ℝ) (w a₀)
      have hμpos : 0 < μ := by
        have ha₀pos : 0 < w a₀ := hposp a₀ ha₀
        have hone : (0 : ℝ) < 1 := by norm_num
        dsimp [μ]
        exact lt_min hone ha₀pos
      have hμle : μ ≤ 1 := by
        dsimp [μ]
        exact min_le_left _ _
      have hbound : ∀ a ∈ p.toFinset, μ ≤ w a := by
        intro a ha
        exact le_trans (by simpa [μ] using (min_le_right (1 : ℝ) (w a₀))) (hmin a ha)
      by_cases hμone : μ = 1
      · have hdom : NetworkFlow.circuitCharacteristicVector p.toFinset ≤ w := by
          intro a
          by_cases ha : a ∈ p.toFinset
          · have hwa : 1 ≤ w a := by
              calc
                (1 : ℝ) = μ := by simpa [hμone]
                _ ≤ w a := hbound a ha
            simpa [NetworkFlow.circuitCharacteristicVector_apply, ha] using hwa
          · have hw_nonneg : 0 ≤ w a := hw.1.nonneg a
            simpa [NetworkFlow.circuitCharacteristicVector_apply, ha] using hw_nonneg
        have hwcir :
            NetworkFlow.IsCirculation P.tail P.head (w - NetworkFlow.circuitCharacteristicVector p.toFinset) := by
          exact feasibleResidual_isCirculation_of_stPathSub P hw hp hdom
        have hwcirObj :
            0 ≤ P.objective (w - NetworkFlow.circuitCharacteristicVector p.toFinset) := by
          exact nonnegativeCirculation_objective_nonneg P hwcir hneg
        have hpSpec := ShortestPathLinearProgram.stPathCharacteristic_spec P hst hp
        have hpObj :
            P.objective w =
              P.objective (w - NetworkFlow.circuitCharacteristicVector p.toFinset) + P.pathLength p := by
          have hwalk :
              walkArcVector p = NetworkFlow.circuitCharacteristicVector p.toFinset :=
            walkArcVector_eq_characteristic_of_nodup hpNodup
          have hwEq :
              (w - NetworkFlow.circuitCharacteristicVector p.toFinset) + walkArcVector p = w := by
            ext a
            rw [hwalk]
            by_cases ha : a ∈ p.toFinset
            · simp [Pi.add_apply, NetworkFlow.circuitCharacteristicVector_apply, ha]
            · simp [Pi.add_apply, NetworkFlow.circuitCharacteristicVector_apply, ha]
          -- The peeled path contributes exactly its path length to the objective.
          calc
            P.objective w =
                P.objective
                  ((w - NetworkFlow.circuitCharacteristicVector p.toFinset) + walkArcVector p) := by
                    rw [hwEq]
            _ = P.objective (w - NetworkFlow.circuitCharacteristicVector p.toFinset) + P.pathLength p := by
                  simpa [hwalk] using
                    objective_add_smul_walkArcVector
                      P (w - NetworkFlow.circuitCharacteristicVector p.toFinset) 1 p
        refine ⟨p, hp, ?_⟩
        linarith
      · have hμlt : μ < 1 := by
          exact lt_of_le_of_ne hμle hμone
        have hwNorm :
            P.IsFeasible ((1 / (1 - μ)) • (w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset)) := by
          exact normalizedResidual_isFeasible_of_stPathSub P hw hp (le_of_lt hμpos) hμlt hbound
        have hμeq : μ = w a₀ := by
          dsimp [μ]
          by_cases ha₀le : w a₀ ≤ 1
          · rw [min_eq_right ha₀le]
          · have hone_lt : 1 < w a₀ := lt_of_not_ge ha₀le
            have : μ = 1 := by
              dsimp [μ]
              rw [min_eq_left (le_of_lt hone_lt)]
            exact False.elim (hμone this)
        have hwalk :
            walkArcVector p = NetworkFlow.circuitCharacteristicVector p.toFinset :=
          walkArcVector_eq_characteristic_of_nodup hpNodup
        have hshrinkRaw :
            (positiveSupport (w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset)).card <
              (positiveSupport w).card := by
          simpa [hwalk] using
            positiveSupport_card_lt_of_sub_smul_walkArcVector
              (z := w) (p := p) hpNodup hμpos hbound ⟨a₀, ha₀, hμeq.symm⟩
        have hscalePos : 0 < 1 / (1 - μ) := by
          have hone_sub_pos : 0 < 1 - μ := by linarith
          positivity
        have hcardlt :
            (positiveSupport ((1 / (1 - μ)) •
              (w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset))).card < n := by
          have hscaled :
              positiveSupport ((1 / (1 - μ)) •
                (w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset)) =
                positiveSupport (w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset) := by
            simpa using
              positiveSupport_smul_of_pos
                (x := w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset) hscalePos
          rw [hscaled]
          simpa [hwcard] using hshrinkRaw
        rcases ih
            (positiveSupport ((1 / (1 - μ)) •
              (w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset))).card
            hcardlt
            (((1 / (1 - μ)) • (w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset)))
            rfl hwNorm with ⟨q, hq, hqle⟩
        let w' : A → ℝ := ((1 / (1 - μ)) • (w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset))
        have hwObj :
            P.objective w = μ * P.pathLength p + (1 - μ) * P.objective w' := by
          have hone_sub_ne : 1 - μ ≠ 0 := by linarith
          have hresEq :
              P.objective (w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset) =
                (1 - μ) * P.objective w' := by
            calc
              P.objective (w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset)
                  = (1 - μ) *
                      ((1 / (1 - μ)) *
                        P.objective (w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset)) := by
                          field_simp [hone_sub_ne]
              _ = (1 - μ) * P.objective w' := by
                    rw [show P.objective w' =
                        (1 / (1 - μ)) *
                          P.objective (w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset) by
                        simp [w', objective_smul]]
          have hwDecomp :
              P.objective w =
                P.objective (w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset) +
                  μ * P.pathLength p := by
            have hwEq :
                (w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset) + μ • walkArcVector p = w := by
              ext a
              rw [hwalk]
              by_cases ha : a ∈ p.toFinset
              · simp [Pi.add_apply, Pi.smul_apply, NetworkFlow.circuitCharacteristicVector_apply, ha]
              · simp [Pi.add_apply, Pi.smul_apply, NetworkFlow.circuitCharacteristicVector_apply, ha]
            calc
              P.objective w =
                  P.objective
                    ((w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset) + μ • walkArcVector p) := by
                      rw [hwEq]
              _ = P.objective (w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset) +
                    μ * P.pathLength p := by
                    simpa [hwalk] using
                      objective_add_smul_walkArcVector
                        P (w - μ • NetworkFlow.circuitCharacteristicVector p.toFinset) μ p
          linarith
        by_cases hpBetter : P.pathLength p ≤ P.objective w'
        · refine ⟨p, hp, ?_⟩
          have hcoeff : 0 ≤ 1 - μ := by linarith
          have hmul :
              (1 - μ) * P.pathLength p ≤ (1 - μ) * P.objective w' :=
            mul_le_mul_of_nonneg_left hpBetter hcoeff
          calc
            P.pathLength p = μ * P.pathLength p + (1 - μ) * P.pathLength p := by ring
            _ ≤ μ * P.pathLength p + (1 - μ) * P.objective w' := by
                simpa [add_assoc, add_left_comm, add_comm] using
                  add_le_add_left hmul (μ * P.pathLength p)
            _ = P.objective w := by rw [hwObj]
        · have hw'Better : P.objective w' ≤ P.pathLength p := le_of_lt (lt_of_not_ge hpBetter)
          refine ⟨q, hq, ?_⟩
          have hcoeff : 0 ≤ μ := le_of_lt hμpos
          have hmul :
              μ * P.objective w' ≤ μ * P.pathLength p :=
            mul_le_mul_of_nonneg_left hw'Better hcoeff
          calc
            P.pathLength q ≤ P.objective w' := hqle
            _ = μ * P.objective w' + (1 - μ) * P.objective w' := by ring
            _ ≤ μ * P.pathLength p + (1 - μ) * P.objective w' := by
                simpa [add_assoc, add_left_comm, add_comm] using
                  add_le_add_right hmul ((1 - μ) * P.objective w')
            _ = P.objective w := by rw [hwObj]
  exact hmain (positiveSupport y).card y rfl hy

/-- If the unit-flow shortest-path program is feasible and the network has a negative-length
directed circuit, the objective is unbounded below on the feasible region. -/
theorem ShortestPathLinearProgram.isUnbounded_of_hasNegativeLengthCircuit
    (P : ShortestPathLinearProgram V A)
    (hfeas : P.HasFeasibleSolution)
    (hneg : P.HasNegativeLengthCircuit) :
    P.IsUnbounded := by
  classical
  rcases hfeas with ⟨x, hx⟩
  rcases hneg with ⟨c, hcircuit, hcneg⟩
  rcases hcircuit with ⟨_, v, hwalk, _⟩
  intro r
  let μ : ℝ := max ((P.objective x - r) / (-P.pathLength c)) 0
  have hμ_nonneg : 0 ≤ μ := by
    exact le_max_right _ _
  have hclosed_balance :
      NetworkFlow.incoming P.head (walkArcVector c) P.s -
        NetworkFlow.outgoing P.tail (walkArcVector c) P.s = 0 := by
    -- A closed directed walk has zero endpoint imbalance at every vertex.
    simpa using directedWalk_balance P hwalk P.s
  have hclosed_value :
      NetworkFlow.stFlowValue P.tail P.head P.s (walkArcVector c) = 0 := by
    -- Converting the source balance back to the `NetworkFlow.stFlowValue` sign convention gives zero value.
    unfold NetworkFlow.stFlowValue
    linarith
  refine ⟨x + μ • walkArcVector c, ?_, ?_⟩
  · rcases hx with ⟨hxflow, hxvalue⟩
    refine ⟨?_, ?_⟩
    · refine
        { nonneg := ?_
          conservation := ?_ }
      · intro a
        -- Nonnegativity is preserved because both the feasible flow and the circuit multiplicities
        -- are coordinatewise nonnegative, and `μ` is nonnegative.
        have hχ : 0 ≤ walkArcVector c a := walkArcVector_nonneg c a
        simpa [Pi.add_apply, Pi.smul_apply] using
          add_nonneg (hxflow.nonneg a) (mul_nonneg hμ_nonneg hχ)
      · intro w hws hwt
        have hcirculation :
            NetworkFlow.incoming P.head (walkArcVector c) w =
              NetworkFlow.outgoing P.tail (walkArcVector c) w := by
          have hbalance :
              NetworkFlow.incoming P.head (walkArcVector c) w -
                NetworkFlow.outgoing P.tail (walkArcVector c) w = 0 := by
            simpa using directedWalk_balance P hwalk w
          exact sub_eq_zero.mp hbalance
        -- The closed-walk vector is a circulation, so adding it preserves conservation.
        calc
          NetworkFlow.incoming P.head (x + μ • walkArcVector c) w
              = NetworkFlow.incoming P.head x w +
                  μ * NetworkFlow.incoming P.head (walkArcVector c) w := by
                    rw [incomingFlow_add, incomingFlow_smul]
          _ = NetworkFlow.outgoing P.tail x w +
                μ * NetworkFlow.outgoing P.tail (walkArcVector c) w := by
                  rw [hxflow.conservation w hws hwt, hcirculation]
          _ = NetworkFlow.outgoing P.tail (x + μ • walkArcVector c) w := by
                rw [outgoingFlow_add, outgoingFlow_smul]
    · -- The circuit multiplicity vector has zero `s,t`-flow value, so the source value stays `1`.
      calc
        NetworkFlow.stFlowValue P.tail P.head P.s (x + μ • walkArcVector c)
            = NetworkFlow.stFlowValue P.tail P.head P.s x +
                μ * NetworkFlow.stFlowValue P.tail P.head P.s (walkArcVector c) := by
                  unfold NetworkFlow.stFlowValue
                  rw [outgoingFlow_add, outgoingFlow_smul, incomingFlow_add, incomingFlow_smul]
                  ring
        _ = 1 + μ * 0 := by rw [hxvalue, hclosed_value]
        _ = 1 := by ring
  · have hdenom_pos : 0 < -P.pathLength c := by
      linarith
    have hμ_lower :
        P.objective x - r ≤ μ * (-P.pathLength c) := by
      have hdiv : (P.objective x - r) / (-P.pathLength c) ≤ μ := by
        exact le_max_left _ _
      exact (div_le_iff₀ hdenom_pos).mp hdiv
    -- Choosing `μ` above the exact threshold forces the objective below the prescribed bound.
    rw [objective_add_smul_walkArcVector]
    linarith

/-- An optimal feasible flow rules out negative-length circuits, because
otherwise part (1) would make the objective unbounded below. -/
private theorem optimalSolution_hasNoNegativeLengthCircuit
    (P : ShortestPathLinearProgram V A) {x : A → ℝ}
    (hx : P.IsOptimalSolution x) :
    P.HasNoNegativeLengthCircuit := by
  classical
  intro c hcircuit
  by_contra hcneg
  have hfeas : P.HasFeasibleSolution := ⟨x, hx.1⟩
  have hunbounded :
      P.IsUnbounded :=
    ShortestPathLinearProgram.isUnbounded_of_hasNegativeLengthCircuit P hfeas
      ⟨c, hcircuit, lt_of_not_ge hcneg⟩
  rcases hunbounded (P.objective x - 1) with ⟨y, hyfeas, hyobj⟩
  -- Compare the supposed optimum against the unbounded feasible point below it.
  have hopt := hx.2 y hyfeas
  linarith

/-- A basic optimum admits a component-reduced row set on which the columns indexed by the
nonzero arc coordinates are linearly independent. -/
private theorem basicOptimal_exists_componentReducedRows_with_linearIndependentSupport
    [Fintype V]
    (P : ShortestPathLinearProgram V A) {x : A → ℝ}
    (hx : P.IsBasicOptimalSolution x) :
    ∃ R : Finset (Fin (Fintype.card V)),
      P.IsComponentReducedRowSet R ∧
        LinearIndependent ℝ
          (fun j : Function.support (ShortestPathLinearProgram.arcCoordinates x) ↦
            fun i : Fin R.card => P.restrictedIncidenceMatrix R i j) := by
  classical
  rcases hx.1 with ⟨R, hR, hbasic⟩
  refine ⟨R, hR, ?_⟩
  exact LinearProgramming.IsBasicSolution.support_columns_linearIndependent hbasic.basic

private theorem restrictedIncidenceMatrix_apply_equivFin
    [Fintype V]
    (P : ShortestPathLinearProgram V A) (R : Finset (Fin (Fintype.card V)))
    (i : Fin R.card) (a : A) :
    P.restrictedIncidenceMatrix R i (Fintype.equivFin A a) =
      digraph_incidence_matrix ℝ P.tail P.head
        ((Fintype.equivFin V).symm ((Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm i).1)
        a := by
  let v := (Fintype.equivFin V).symm ((Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm i).1
  change digraph_incidence_matrix ℝ P.tail P.head v
    ((Fintype.equivFin A).symm (Fintype.equivFin A a)) = digraph_incidence_matrix ℝ P.tail P.head v a
  rw [Equiv.symm_apply_apply]

/-- A supported loop would give a zero incidence column, so support-column
linear independence rules supported loops out immediately. -/
private theorem supportColumnsLinearIndependent_forces_noSupportedLoop
    [Fintype V]
    (P : ShortestPathLinearProgram V A)
    {x : A → ℝ}
    {R : Finset (Fin (Fintype.card V))}
    (hlin :
      LinearIndependent ℝ
        (fun j : Function.support (ShortestPathLinearProgram.arcCoordinates x) ↦
          fun i : Fin R.card => P.restrictedIncidenceMatrix R i j))
    {a : A} (ha : x a ≠ 0) :
    P.tail a ≠ P.head a := by
  classical
  intro hloop
  let j : Function.support (ShortestPathLinearProgram.arcCoordinates x) :=
    ⟨(Fintype.equivFin A) a, by
      simpa [ShortestPathLinearProgram.arcCoordinates] using ha⟩
  have hzero :
      (fun i : Fin R.card => P.restrictedIncidenceMatrix R i j) = 0 := by
    ext i
    -- A loop contributes zero in every incidence row.
    simp only [j, Pi.zero_apply, restrictedIncidenceMatrix_apply_equivFin,
      digraph_incidence_matrix, hloop, sub_self]
  exact (hlin.ne_zero j) hzero

/-- Two distinct supported arcs cannot have the same ordered endpoints or
opposite ordered endpoints, because their restricted incidence columns would then agree up to a
nonzero scalar. -/
private theorem supportColumnsLinearIndependent_forcesNoParallelOrOppositeSupportedPair
    [Fintype V]
    (P : ShortestPathLinearProgram V A)
    {x : A → ℝ}
    {R : Finset (Fin (Fintype.card V))}
    (hlin :
      LinearIndependent ℝ
        (fun j : Function.support (ShortestPathLinearProgram.arcCoordinates x) ↦
          fun i : Fin R.card => P.restrictedIncidenceMatrix R i j))
    {a b : A} (ha : x a ≠ 0) (hb : x b ≠ 0) (hne : a ≠ b)
    (hends :
      (P.tail a = P.tail b ∧ P.head a = P.head b) ∨
        (P.tail a = P.head b ∧ P.head a = P.tail b)) :
    False := by
  classical
  let col := fun j : Function.support (ShortestPathLinearProgram.arcCoordinates x) ↦
    fun i : Fin R.card => P.restrictedIncidenceMatrix R i j
  let j : Function.support (ShortestPathLinearProgram.arcCoordinates x) :=
    ⟨(Fintype.equivFin A) a, by
      simpa [ShortestPathLinearProgram.arcCoordinates] using ha⟩
  let k : Function.support (ShortestPathLinearProgram.arcCoordinates x) :=
    ⟨(Fintype.equivFin A) b, by
      simpa [ShortestPathLinearProgram.arcCoordinates] using hb⟩
  have hjk : j ≠ k := by
    intro hjk_eq
    apply hne
    apply (Fintype.equivFin A).injective
    exact congrArg Subtype.val hjk_eq
  rcases hends with ⟨htail, hhead⟩ | ⟨htail, hhead⟩
  · have hcols : col j = col k := by
      ext i
      -- Equal ordered endpoints give identical restricted incidence columns row by row.
      simp only [col, j, k, restrictedIncidenceMatrix_apply_equivFin,
        digraph_incidence_matrix, htail, hhead]
    have hjk_eq : j = k :=
      LinearIndependent.eq_of_smul_apply_eq_smul_apply hlin (1 : ℝ) (1 : ℝ) j k one_ne_zero
        (by simpa [col] using hcols)
    exact hjk hjk_eq
  · have hcols : col j = - col k := by
      ext i
      -- Swapping the ordered endpoints negates the corresponding incidence column.
      simp only [col, j, k, Pi.neg_apply, restrictedIncidenceMatrix_apply_equivFin,
        digraph_incidence_matrix, htail, hhead, neg_sub]
    have hjk_eq : j = k :=
      LinearIndependent.eq_of_smul_apply_eq_smul_apply hlin (1 : ℝ) (-1 : ℝ) j k one_ne_zero
        (by simpa [col] using hcols)
    exact hjk hjk_eq

open scoped Classical in
/-- Support-column independence packages undirected support adjacency by a
unique supported arc joining distinct vertices. -/
private theorem supportedGraphAdj_iff_existsUniqueArc
    [Fintype V]
    (P : ShortestPathLinearProgram V A)
    {x : A → ℝ}
    {R : Finset (Fin (Fintype.card V))}
    (hlin :
      LinearIndependent ℝ
        (fun j : Function.support (ShortestPathLinearProgram.arcCoordinates x) ↦
          fun i : Fin R.card => P.restrictedIncidenceMatrix R i j))
    {u v : V} :
    let F : Finset A := Finset.univ.filter fun a ↦ x a ≠ 0
    let G := (NetworkFlow.arcInducedDigraph P.tail P.head F).toSimpleGraphInclusive
    G.Adj u v ↔
      u ≠ v ∧ ∃! a,
        a ∈ F ∧ ((P.tail a = u ∧ P.head a = v) ∨ (P.tail a = v ∧ P.head a = u)) := by
  classical
  let F : Finset A := Finset.univ.filter fun a ↦ x a ≠ 0
  let G := (NetworkFlow.arcInducedDigraph P.tail P.head F).toSimpleGraphInclusive
  change G.Adj u v ↔
      u ≠ v ∧ ∃! a,
        a ∈ F ∧ ((P.tail a = u ∧ P.head a = v) ∨ (P.tail a = v ∧ P.head a = u))
  constructor
  · intro huv
    -- Unpack the support-graph edge into one oriented supported arc, then use column
    -- independence to rule out any competing supported realization of the same undirected edge.
    simp [G, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv
    rcases huv with ⟨huv_ne, huv | huv⟩
    · rw [NetworkFlow.arcInducedDigraph_adj_iff P.tail P.head F u v] at huv
      rcases huv with ⟨a, haF, htail, hhead⟩
      refine ⟨huv_ne, ⟨a, ⟨haF, Or.inl ⟨htail, hhead⟩⟩, ?_⟩⟩
      intro b hb
      rcases hb with ⟨hbF, (⟨htail', hhead'⟩ | ⟨htail', hhead'⟩)⟩
      · by_cases hba : b = a
        · exact hba
        · exfalso
          have ha : x a ≠ 0 := (Finset.mem_filter.mp haF).2
          have hb' : x b ≠ 0 := (Finset.mem_filter.mp hbF).2
          exact supportColumnsLinearIndependent_forcesNoParallelOrOppositeSupportedPair
            P hlin ha hb' (fun hab ↦ hba hab.symm)
            (Or.inl ⟨htail.trans htail'.symm, hhead.trans hhead'.symm⟩)
      · by_cases hba : b = a
        · exact hba
        · exfalso
          have ha : x a ≠ 0 := (Finset.mem_filter.mp haF).2
          have hb' : x b ≠ 0 := (Finset.mem_filter.mp hbF).2
          exact supportColumnsLinearIndependent_forcesNoParallelOrOppositeSupportedPair
            P hlin ha hb' (fun hab ↦ hba hab.symm)
            (Or.inr ⟨htail.trans hhead'.symm, hhead.trans htail'.symm⟩)
    · rw [NetworkFlow.arcInducedDigraph_adj_iff P.tail P.head F v u] at huv
      rcases huv with ⟨a, haF, htail, hhead⟩
      refine ⟨huv_ne, ⟨a, ⟨haF, Or.inr ⟨htail, hhead⟩⟩, ?_⟩⟩
      intro b hb
      rcases hb with ⟨hbF, (⟨htail', hhead'⟩ | ⟨htail', hhead'⟩)⟩
      · by_cases hba : b = a
        · exact hba
        · exfalso
          have ha : x a ≠ 0 := (Finset.mem_filter.mp haF).2
          have hb' : x b ≠ 0 := (Finset.mem_filter.mp hbF).2
          exact supportColumnsLinearIndependent_forcesNoParallelOrOppositeSupportedPair
            P hlin ha hb' (fun hab ↦ hba hab.symm)
            (Or.inr ⟨htail.trans hhead'.symm, hhead.trans htail'.symm⟩)
      · by_cases hba : b = a
        · exact hba
        · exfalso
          have ha : x a ≠ 0 := (Finset.mem_filter.mp haF).2
          have hb' : x b ≠ 0 := (Finset.mem_filter.mp hbF).2
          exact supportColumnsLinearIndependent_forcesNoParallelOrOppositeSupportedPair
            P hlin ha hb' (fun hab ↦ hba hab.symm)
            (Or.inl ⟨htail.trans htail'.symm, hhead.trans hhead'.symm⟩)
  · rintro ⟨huv_ne, ⟨a, ⟨haF, hends⟩, _⟩⟩
    -- Conversely, the unique supported arc is already a witness for the corresponding undirected
    -- support edge.
    simp [G, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    refine ⟨huv_ne, ?_⟩
    rcases hends with ⟨htail, hhead⟩ | ⟨htail, hhead⟩
    · left
      rw [NetworkFlow.arcInducedDigraph_adj_iff P.tail P.head F u v]
      exact ⟨a, haF, htail, hhead⟩
    · right
      rw [NetworkFlow.arcInducedDigraph_adj_iff P.tail P.head F v u]
      exact ⟨a, haF, htail, hhead⟩

open scoped Classical in
/-- Every supported arc contributes its endpoint pair as an undirected
support edge once support-column independence has ruled out loops. -/
private theorem supportedGraph_adj_of_supportedArc
    [Fintype V]
    (P : ShortestPathLinearProgram V A)
    {x : A → ℝ}
    {R : Finset (Fin (Fintype.card V))}
    (hlin :
      LinearIndependent ℝ
        (fun j : Function.support (ShortestPathLinearProgram.arcCoordinates x) ↦
          fun i : Fin R.card => P.restrictedIncidenceMatrix R i j))
    {a : A} (ha : x a ≠ 0) :
    let F : Finset A := Finset.univ.filter fun b ↦ x b ≠ 0
    let G := (NetworkFlow.arcInducedDigraph P.tail P.head F).toSimpleGraphInclusive
    G.Adj (P.tail a) (P.head a) := by
  classical
  let F : Finset A := Finset.univ.filter fun b ↦ x b ≠ 0
  let G := (NetworkFlow.arcInducedDigraph P.tail P.head F).toSimpleGraphInclusive
  change G.Adj (P.tail a) (P.head a)
  have htail_head : P.tail a ≠ P.head a :=
    supportColumnsLinearIndependent_forces_noSupportedLoop P hlin ha
  -- The adjacency adapter turns the supported arc itself into the unique support witness.
  refine (supportedGraphAdj_iff_existsUniqueArc (P := P) (x := x) (R := R) hlin
    (u := P.tail a) (v := P.head a)).2 ?_
  refine ⟨htail_head, ⟨a, ?_, ?_⟩⟩
  · refine ⟨by simp [ha], Or.inl ⟨rfl, rfl⟩⟩
  · intro b hb
    rcases hb with ⟨hbF, (⟨htail, hhead⟩ | ⟨htail, hhead⟩)⟩
    · by_cases hba : b = a
      · exact hba
      · exfalso
        have hb' : x b ≠ 0 := (Finset.mem_filter.mp hbF).2
        exact supportColumnsLinearIndependent_forcesNoParallelOrOppositeSupportedPair
          P hlin ha hb' (fun hab ↦ hba hab.symm) (Or.inl ⟨htail.symm, hhead.symm⟩)
    · by_cases hba : b = a
      · exact hba
      · exfalso
        have hb' : x b ≠ 0 := (Finset.mem_filter.mp hbF).2
        exact supportColumnsLinearIndependent_forcesNoParallelOrOppositeSupportedPair
          P hlin ha hb' (fun hab ↦ hba hab.symm) (Or.inr ⟨hhead.symm, htail.symm⟩)

/-- `restrictedRowVertex R i` is the original vertex represented by the
retained balance row `i`. -/
private noncomputable def restrictedRowVertex
    [Fintype V]
    (R : Finset (Fin (Fintype.card V))) (i : Fin R.card) : V :=
  (Fintype.equivFin V).symm (((Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm i).1)

/-- A supported arc gives a nonzero coordinate in the reindexed
arc vector. -/
private theorem arcCoordinates_ne_zero_of_ne_zero
    {x : A → ℝ} {a : A} (ha : x a ≠ 0) :
    ShortestPathLinearProgram.arcCoordinates x (Fintype.equivFin A a) ≠ 0 := by
  classical
  -- The canonical `Fin` reindexing does not change whether a coordinate is zero.
  simpa [ShortestPathLinearProgram.arcCoordinates] using ha

/-- Package a supported arc as an index of the exact support subtype used
by the restricted incidence-column family. -/
private noncomputable def supportIndexOfArc
    (x : A → ℝ) {a : A} (ha : x a ≠ 0) :
    Function.support (ShortestPathLinearProgram.arcCoordinates x) :=
  ⟨Fintype.equivFin A a, arcCoordinates_ne_zero_of_ne_zero (x := x) ha⟩

open scoped Classical in
/-- Adding a single support coefficient adds exactly that restricted
incidence column to the linear combination. -/
private theorem restrictedIncidenceAddSingleCoefficientSum
    [Fintype V]
    (P : ShortestPathLinearProgram V A)
    {x : A → ℝ}
    {R : Finset (Fin (Fintype.card V))}
    (σ : Function.support (ShortestPathLinearProgram.arcCoordinates x) → ℝ)
    (j : Function.support (ShortestPathLinearProgram.arcCoordinates x)) (r : ℝ) :
    (∑ k : Function.support (ShortestPathLinearProgram.arcCoordinates x),
        (σ k + if k = j then r else 0) •
          (fun i : Fin R.card => P.restrictedIncidenceMatrix R i k)) =
      (∑ k : Function.support (ShortestPathLinearProgram.arcCoordinates x),
          σ k • (fun i : Fin R.card => P.restrictedIncidenceMatrix R i k)) +
        r • (fun i : Fin R.card => P.restrictedIncidenceMatrix R i j) := by
  classical
  -- Rewrite the updated coefficient family as the old relation plus one singleton column.
  simp_rw [add_smul]
  rw [Finset.sum_add_distrib]
  simp

open scoped Classical in
/-- Traversing a supported arc contributes the restricted endpoint-delta
vector, with sign determined by whether the stored orientation agrees with the traversal. -/
private theorem restrictedIncidenceColumn_eq_endpoint_delta
    [Fintype V]
    (P : ShortestPathLinearProgram V A)
    (R : Finset (Fin (Fintype.card V)))
    {a : A} {u v : V} (hne : u ≠ v)
    (hends : (P.tail a = u ∧ P.head a = v) ∨ (P.tail a = v ∧ P.head a = u)) :
    let sign : ℝ := if P.tail a = u ∧ P.head a = v then 1 else -1
    sign • (fun i : Fin R.card => P.restrictedIncidenceMatrix R i (Fintype.equivFin A a)) =
      fun i : Fin R.card ↦
        (if restrictedRowVertex R i = v then (1 : ℝ) else 0) -
          (if restrictedRowVertex R i = u then 1 else 0) := by
  classical
  rcases hends with hforward | hreverse
  · -- In the forward orientation, the restricted column is already the endpoint delta.
    have htail_ne_head : P.tail a ≠ P.head a := by
      simpa [hforward.1, hforward.2] using hne
    have hsign : (if P.tail a = u ∧ P.head a = v then (1 : ℝ) else -1) = 1 := by
      simp [hforward]
    ext i
    by_cases hiv : restrictedRowVertex R i = v
    · have hentry :
          P.restrictedIncidenceMatrix R i (Fintype.equivFin A a) = 1 := by
        have hw_head : restrictedRowVertex R i = P.head a := by
          simpa [hforward.2] using hiv
        have hentry' :
            digraph_incidence_matrix ℝ P.tail P.head (restrictedRowVertex R i) a = 1 := by
          simpa [hw_head] using (digraph_incidence_matrix_head ℝ P.tail P.head a htail_ne_head)
        simpa [ShortestPathLinearProgram.restrictedIncidenceMatrix,
          ShortestPathLinearProgram.incidenceMatrix, restrictedRowVertex] using hentry'
      rw [Pi.smul_apply, hsign, hentry]
      have hvu : v ≠ u := hne.symm
      simp [hiv, hvu]
    · by_cases hiu : restrictedRowVertex R i = u
      · have hentry :
            P.restrictedIncidenceMatrix R i (Fintype.equivFin A a) = -1 := by
          have hw_tail : restrictedRowVertex R i = P.tail a := by
            simpa [hforward.1] using hiu
          have hentry' :
              digraph_incidence_matrix ℝ P.tail P.head (restrictedRowVertex R i) a = -1 := by
            simpa [hw_tail] using (digraph_incidence_matrix_tail ℝ P.tail P.head a htail_ne_head)
          simpa [ShortestPathLinearProgram.restrictedIncidenceMatrix,
            ShortestPathLinearProgram.incidenceMatrix, restrictedRowVertex] using hentry'
        rw [Pi.smul_apply, hsign, hentry]
        have huv : u ≠ v := hne
        simp [hiu, huv]
      · have hentry :
            P.restrictedIncidenceMatrix R i (Fintype.equivFin A a) = 0 := by
          have hw_tail : restrictedRowVertex R i ≠ P.tail a := by
            simpa [hforward.1] using hiu
          have hw_head : restrictedRowVertex R i ≠ P.head a := by
            simpa [hforward.2] using hiv
          simpa [ShortestPathLinearProgram.restrictedIncidenceMatrix,
            ShortestPathLinearProgram.incidenceMatrix, restrictedRowVertex] using
            (digraph_incidence_matrix_eq_zero_of_ne_endpoints ℝ P.tail P.head hw_tail hw_head)
        rw [Pi.smul_apply, hsign, hentry]
        simp [hiv, hiu]
  · -- The reverse orientation contributes the negated endpoint delta.
    have htail_ne_head : P.tail a ≠ P.head a := by
      simpa [hreverse.1, hreverse.2] using hne.symm
    have hnot_forward : ¬ (P.tail a = u ∧ P.head a = v) := by
      intro hforward
      exact hne (hforward.1.symm.trans hreverse.1)
    have hsign : (if P.tail a = u ∧ P.head a = v then (1 : ℝ) else -1) = -1 := by
      simp [hnot_forward]
    ext i
    by_cases hiv : restrictedRowVertex R i = v
    · have hentry :
          P.restrictedIncidenceMatrix R i (Fintype.equivFin A a) = -1 := by
        have hw_tail : restrictedRowVertex R i = P.tail a := by
          simpa [hreverse.1] using hiv
        have hentry' :
            digraph_incidence_matrix ℝ P.tail P.head (restrictedRowVertex R i) a = -1 := by
          simpa [hw_tail] using (digraph_incidence_matrix_tail ℝ P.tail P.head a htail_ne_head)
        simpa [ShortestPathLinearProgram.restrictedIncidenceMatrix,
          ShortestPathLinearProgram.incidenceMatrix, restrictedRowVertex] using hentry'
      rw [Pi.smul_apply, hsign, hentry]
      have hvu : v ≠ u := hne.symm
      simp [hiv, hvu]
    · by_cases hiu : restrictedRowVertex R i = u
      · have hentry :
            P.restrictedIncidenceMatrix R i (Fintype.equivFin A a) = 1 := by
          have hw_head : restrictedRowVertex R i = P.head a := by
            simpa [hreverse.2] using hiu
          have hentry' :
              digraph_incidence_matrix ℝ P.tail P.head (restrictedRowVertex R i) a = 1 := by
            simpa [hw_head] using (digraph_incidence_matrix_head ℝ P.tail P.head a htail_ne_head)
          simpa [ShortestPathLinearProgram.restrictedIncidenceMatrix,
            ShortestPathLinearProgram.incidenceMatrix, restrictedRowVertex] using hentry'
        rw [Pi.smul_apply, hsign, hentry]
        have huv : u ≠ v := hne
        simp [hiu, huv]
      · have hentry :
            P.restrictedIncidenceMatrix R i (Fintype.equivFin A a) = 0 := by
          have hw_tail : restrictedRowVertex R i ≠ P.tail a := by
            simpa [hreverse.1] using hiv
          have hw_head : restrictedRowVertex R i ≠ P.head a := by
            simpa [hreverse.2] using hiu
          simpa [ShortestPathLinearProgram.restrictedIncidenceMatrix,
            ShortestPathLinearProgram.incidenceMatrix, restrictedRowVertex] using
            (digraph_incidence_matrix_eq_zero_of_ne_endpoints ℝ P.tail P.head hw_tail hw_head)
        rw [Pi.smul_apply, hsign, hentry]
        simp [hiv, hiu]

open scoped Classical in
/-- A walk in the supported undirected graph yields a signed restricted
incidence relation telescoping to the endpoint-delta vector on the retained rows. -/
private theorem supportedWalkRestrictedIncidence_telescopes
    [Fintype V]
    (P : ShortestPathLinearProgram V A)
    {x : A → ℝ}
    {R : Finset (Fin (Fintype.card V))}
    {F : Finset A}
    {G : SimpleGraph V}
    (hAdj :
      ∀ {u v : V}, G.Adj u v ↔
        u ≠ v ∧ ∃! a,
          a ∈ F ∧ ((P.tail a = u ∧ P.head a = v) ∨ (P.tail a = v ∧ P.head a = u)))
    (hF : F = Finset.univ.filter fun a ↦ x a ≠ 0)
    {u v : V} (q : G.Walk u v) :
    ∃ σ : Function.support (ShortestPathLinearProgram.arcCoordinates x) → ℝ,
      ((∑ j : Function.support (ShortestPathLinearProgram.arcCoordinates x),
          σ j • (fun i : Fin R.card => P.restrictedIncidenceMatrix R i j)) =
        (fun i : Fin R.card ↦
          (if restrictedRowVertex R i = v then (1 : ℝ) else 0) -
            (if restrictedRowVertex R i = u then 1 else 0))) ∧
      (∀ j : Function.support (ShortestPathLinearProgram.arcCoordinates x), σ j ≠ 0 →
          s(P.tail ((Fintype.equivFin A).symm j.1), P.head ((Fintype.equivFin A).symm j.1))
            ∈ q.edges) := by
  classical
  induction q with
  | nil =>
      refine ⟨fun _ ↦ 0, ?_, ?_⟩
      · -- The empty walk telescopes to the zero endpoint delta.
        ext i
        simp
      · intro j hσ
        exact False.elim (hσ rfl)
  | @cons u w v huw q ih =>
      rcases ih with ⟨σ, hσsum, hσsupp⟩
      rcases (hAdj (u := u) (v := w)).1 huw with ⟨huw_ne, ⟨a, ⟨haF, hends⟩, _⟩⟩
      have ha : x a ≠ 0 := by
        rw [hF] at haF
        exact (Finset.mem_filter.mp haF).2
      let j : Function.support (ShortestPathLinearProgram.arcCoordinates x) := supportIndexOfArc x ha
      let sign : ℝ := if P.tail a = u ∧ P.head a = w then 1 else -1
      have hedge :
          s(P.tail a, P.head a) = s(u, w) := by
        rcases hends with ⟨htail, hhead⟩ | ⟨htail, hhead⟩
        · simpa [htail, hhead]
        · simpa [htail, hhead]
      have hcol :
          sign • (fun i : Fin R.card => P.restrictedIncidenceMatrix R i j) =
            (fun i : Fin R.card ↦
              (if restrictedRowVertex R i = w then (1 : ℝ) else 0) -
                (if restrictedRowVertex R i = u then 1 else 0)) := by
        simpa [j, sign, supportIndexOfArc] using
          (restrictedIncidenceColumn_eq_endpoint_delta (P := P) (R := R)
            (a := a) (u := u) (v := w) huw_ne hends)
      have hdelta :
          (fun i : Fin R.card ↦
            ((if restrictedRowVertex R i = v then (1 : ℝ) else 0) -
                (if restrictedRowVertex R i = w then 1 else 0)) +
              ((if restrictedRowVertex R i = w then (1 : ℝ) else 0) -
                (if restrictedRowVertex R i = u then 1 else 0))) =
            (fun i : Fin R.card ↦
              (if restrictedRowVertex R i = v then (1 : ℝ) else 0) -
                (if restrictedRowVertex R i = u then 1 else 0)) := by
        ext i
        simp
      refine ⟨fun k ↦ σ k + if k = j then sign else 0, ?_, ?_⟩
      · -- Add the first-edge column to the suffix relation and let the endpoint deltas telescope.
        calc
          (∑ k : Function.support (ShortestPathLinearProgram.arcCoordinates x),
              (σ k + if k = j then sign else 0) •
                (fun i : Fin R.card => P.restrictedIncidenceMatrix R i k)) =
              (∑ k : Function.support (ShortestPathLinearProgram.arcCoordinates x),
                  σ k • (fun i : Fin R.card => P.restrictedIncidenceMatrix R i k)) +
                sign • (fun i : Fin R.card => P.restrictedIncidenceMatrix R i j) := by
                  simpa [j, sign] using
                    (restrictedIncidenceAddSingleCoefficientSum
                      (P := P) (x := x) (R := R) σ j sign)
          _ =
              (fun i : Fin R.card ↦
                (if restrictedRowVertex R i = v then (1 : ℝ) else 0) -
                  (if restrictedRowVertex R i = w then 1 else 0)) +
                (fun i : Fin R.card ↦
                  (if restrictedRowVertex R i = w then (1 : ℝ) else 0) -
                    (if restrictedRowVertex R i = u then 1 else 0)) := by
                rw [hσsum, hcol]
          _ =
              (fun i : Fin R.card ↦
                (if restrictedRowVertex R i = v then (1 : ℝ) else 0) -
                  (if restrictedRowVertex R i = u then 1 else 0)) := hdelta
      · intro k hk
        by_cases hkj : k = j
        · -- The new nonzero coefficient is carried by the first traversed support edge.
          subst hkj
          have hjval : (Fintype.equivFin A).symm j.1 = a := by
            simp [j, supportIndexOfArc]
          have hmem :
              s(P.tail ((Fintype.equivFin A).symm j.1),
                  P.head ((Fintype.equivFin A).symm j.1)) ∈
                (SimpleGraph.Walk.cons huw q).edges := by
            rw [SimpleGraph.Walk.edges_cons]
            rw [hjval]
            simp [hedge]
          simpa [hjval] using hmem
        · -- Any other nonzero coefficient already came from the suffix walk.
          have hσk : σ k ≠ 0 := by
            intro hzero
            apply hk
            simp [hkj, hzero]
          have hmem :
              s(P.tail ((Fintype.equivFin A).symm k.1),
                  P.head ((Fintype.equivFin A).symm k.1)) ∈ q.edges :=
            hσsupp k hσk
          simpa [SimpleGraph.Walk.edges_cons] using Or.inr hmem

open scoped Classical in
/-- An undirected support cycle gives a nontrivial linear dependence among
the restricted incidence columns indexed by the nonzero arc coordinates. -/
private theorem restrictedIncidenceColumns_dependent_of_undirectedCycle
    [Fintype V]
    (P : ShortestPathLinearProgram V A)
    {x : A → ℝ}
    {R : Finset (Fin (Fintype.card V))}
    {F : Finset A}
    {G : SimpleGraph V}
    (hAdj :
      ∀ {u v : V}, G.Adj u v ↔
        u ≠ v ∧ ∃! a,
          a ∈ F ∧ ((P.tail a = u ∧ P.head a = v) ∨ (P.tail a = v ∧ P.head a = u)))
    (hF : F = Finset.univ.filter fun a ↦ x a ≠ 0)
    (hcycle : ∃ u, ∃ q : G.Walk u u, q.IsCycle) :
    ¬ LinearIndependent ℝ
      (fun j : Function.support (ShortestPathLinearProgram.arcCoordinates x) ↦
        fun i : Fin R.card => P.restrictedIncidenceMatrix R i j) := by
  classical
  rcases hcycle with ⟨u, p, hpcycle⟩
  rcases SimpleGraph.Walk.not_nil_iff.mp hpcycle.not_nil with ⟨w, huw, q, hpcons⟩
  have hpcycle' : (SimpleGraph.Walk.cons huw q).IsCycle := by
    simpa [hpcons] using hpcycle
  have hqinfo := (SimpleGraph.Walk.cons_isCycle_iff q huw).1 hpcycle'
  rcases hqinfo with ⟨_, hfirst_not_mem⟩
  rcases (hAdj (u := u) (v := w)).1 huw with ⟨huw_ne, ⟨a, ⟨haF, hends⟩, _⟩⟩
  have ha : x a ≠ 0 := by
    rw [hF] at haF
    exact (Finset.mem_filter.mp haF).2
  let j : Function.support (ShortestPathLinearProgram.arcCoordinates x) := supportIndexOfArc x ha
  let sign : ℝ := if P.tail a = u ∧ P.head a = w then 1 else -1
  rcases supportedWalkRestrictedIncidence_telescopes
      (P := P) (x := x) (R := R) (F := F) (G := G) hAdj hF q with
    ⟨σ, hσsum, hσsupp⟩
  have hedge :
      s(P.tail a, P.head a) = s(u, w) := by
    rcases hends with ⟨htail, hhead⟩ | ⟨htail, hhead⟩
    · simpa [htail, hhead]
    · simpa [htail, hhead]
  have hσj_zero : σ j = 0 := by
    by_contra hσj
    have hmem :
        s(P.tail ((Fintype.equivFin A).symm j.1),
            P.head ((Fintype.equivFin A).symm j.1)) ∈ q.edges :=
      hσsupp j hσj
    have hjval : (Fintype.equivFin A).symm j.1 = a := by
      simp [j, supportIndexOfArc]
    have hmem' : s(P.tail a, P.head a) ∈ q.edges := by
      simpa [hjval] using hmem
    exact hfirst_not_mem (hedge ▸ hmem')
  have hcol :
      sign • (fun i : Fin R.card => P.restrictedIncidenceMatrix R i j) =
        (fun i : Fin R.card ↦
          (if restrictedRowVertex R i = w then (1 : ℝ) else 0) -
            (if restrictedRowVertex R i = u then 1 else 0)) := by
    simpa [j, sign, supportIndexOfArc] using
      (restrictedIncidenceColumn_eq_endpoint_delta (P := P) (R := R)
        (a := a) (u := u) (v := w) huw_ne hends)
  have hzero :
      (fun i : Fin R.card ↦
        ((if restrictedRowVertex R i = u then (1 : ℝ) else 0) -
            (if restrictedRowVertex R i = w then 1 else 0)) +
          ((if restrictedRowVertex R i = w then (1 : ℝ) else 0) -
            (if restrictedRowVertex R i = u then 1 else 0))) = 0 := by
    ext i
    simp
  rw [Fintype.not_linearIndependent_iff]
  refine ⟨fun k ↦ σ k + if k = j then sign else 0, ?_, ?_⟩
  · -- The suffix contributes `δ_u - δ_w`; adding the first edge gives `δ_w - δ_u`.
    calc
      (∑ k : Function.support (ShortestPathLinearProgram.arcCoordinates x),
          (σ k + if k = j then sign else 0) •
            (fun i : Fin R.card => P.restrictedIncidenceMatrix R i k)) =
          (∑ k : Function.support (ShortestPathLinearProgram.arcCoordinates x),
              σ k • (fun i : Fin R.card => P.restrictedIncidenceMatrix R i k)) +
            sign • (fun i : Fin R.card => P.restrictedIncidenceMatrix R i j) := by
              simp_rw [add_smul]
              rw [Finset.sum_add_distrib]
              simp
      _ =
          (fun i : Fin R.card ↦
            (if restrictedRowVertex R i = u then (1 : ℝ) else 0) -
              (if restrictedRowVertex R i = w then 1 else 0)) +
            sign • (fun i : Fin R.card => P.restrictedIncidenceMatrix R i j) := by
              simpa using
                congrArg
                  (fun f : Fin R.card → ℝ ↦
                    f + sign • (fun i : Fin R.card => P.restrictedIncidenceMatrix R i j))
                  hσsum
      _ =
          (fun i : Fin R.card ↦
            (if restrictedRowVertex R i = u then (1 : ℝ) else 0) -
              (if restrictedRowVertex R i = w then 1 else 0)) +
            (fun i : Fin R.card ↦
              (if restrictedRowVertex R i = w then (1 : ℝ) else 0) -
                (if restrictedRowVertex R i = u then 1 else 0)) := by
              rw [hcol]
      _ = 0 := hzero
  · -- The first supported edge carries the new nonzero coefficient, so the dependence is nontrivial.
    refine ⟨j, ?_⟩
    by_cases hforward : P.tail a = u ∧ P.head a = w
    · simpa [j, sign, hσj_zero, hforward]
    · simpa [j, sign, hσj_zero, hforward]

/-- A feasible unit-flow shortest-path program has an optimal solution if every directed circuit
has nonnegative length. -/
theorem ShortestPathLinearProgram.hasOptimalSolution_of_hasNoNegativeLengthCircuit
    (P : ShortestPathLinearProgram V A)
    (hfeas : P.HasFeasibleSolution)
    (hneg : P.HasNoNegativeLengthCircuit) :
    P.HasOptimalSolution := by
  classical
  rcases hfeas with ⟨x, hx⟩
  have hst : P.s ≠ P.t :=
    ShortestPathLinearProgram.IsFeasible.source_ne_sink (P := P) (x := x) hx
  have hpathsNonempty : {p : List A | P.IsStPath p}.Nonempty := by
    rcases ShortestPathLinearProgram.exists_stPath_le_objective P hx hneg with ⟨p, hp, _⟩
    exact ⟨p, hp⟩
  have hpathsFinite : {p : List A | P.IsStPath p}.Finite := by
    refine (List.finite_length_le A (Fintype.card A)).subset ?_
    intro p hp
    have hnodupArcs : p.Nodup :=
      directedWalk_nodup_of_verticesNodup P hp.1 hp.2
    exact List.Nodup.length_le_card hnodupArcs
  rcases Set.exists_min_image {p : List A | P.IsStPath p} P.pathLength hpathsFinite hpathsNonempty
      with ⟨p, hp, hpmin⟩
  have hpSpec := ShortestPathLinearProgram.stPathCharacteristic_spec P hst hp
  refine ⟨NetworkFlow.circuitCharacteristicVector p.toFinset, ?_⟩
  refine ⟨hpSpec.1, ?_⟩
  intro y hy
  rcases ShortestPathLinearProgram.exists_stPath_le_objective P hy hneg with ⟨q, hq, hqle⟩
  -- Minimize over the finite family of `s,t`-paths and compare an arbitrary feasible flow by the
  -- comparison lemma above.
  calc
    P.objective (NetworkFlow.circuitCharacteristicVector p.toFinset) = P.pathLength p := hpSpec.2
    _ ≤ P.pathLength q := hpmin q hq
    _ ≤ P.objective y := hqle

open scoped Classical in
/-- A basic optimal solution packages a single supported digraph whose
undirected support graph is acyclic and whose adjacency is witnessed by unique supported arcs. -/
private theorem basicOptimal_supportGraphAcyclic
    [Fintype V]
    (P : ShortestPathLinearProgram V A)
    {x : A → ℝ}
    (hx : P.IsBasicOptimalSolution x) :
    ∃ (R : Finset (Fin (Fintype.card V))) (F : Finset A) (G : SimpleGraph V),
      F = Finset.univ.filter (fun a ↦ x a ≠ 0) ∧
      G = (NetworkFlow.arcInducedDigraph P.tail P.head F).toSimpleGraphInclusive ∧
      (∀ {u v : V}, G.Adj u v ↔
        u ≠ v ∧ ∃! a,
          a ∈ F ∧ ((P.tail a = u ∧ P.head a = v) ∨ (P.tail a = v ∧ P.head a = u))) ∧
      (∀ {a : A}, x a ≠ 0 → G.Adj (P.tail a) (P.head a)) ∧
      G.IsAcyclic := by
  classical
  rcases basicOptimal_exists_componentReducedRows_with_linearIndependentSupport P hx with
    ⟨R, _, hlinR⟩
  let F : Finset A := Finset.univ.filter fun a ↦ x a ≠ 0
  let G := (NetworkFlow.arcInducedDigraph P.tail P.head F).toSimpleGraphInclusive
  refine ⟨R, F, G, rfl, rfl, ?_, ?_, ?_⟩
  · intro u v
    -- Translate support-graph adjacency into the unique-supported-arc interface induced by `hlinR`.
    simpa [F, G] using
      (supportedGraphAdj_iff_existsUniqueArc (P := P) (x := x) (R := R) hlinR (u := u) (v := v))
  · intro a ha
    -- Every supported arc yields its endpoint edge in the undirected support graph.
    simpa [F, G] using
      (supportedGraph_adj_of_supportedArc (P := P) (x := x) (R := R) hlinR ha)
  · -- Support-column independence already forbids every undirected support cycle.
    by_contra hnotAcyc
    rcases (SimpleGraph.exists_girth_eq_length (G := G)).2 hnotAcyc with
      ⟨u, q, hqcycle, _⟩
    exact
      restrictedIncidenceColumns_dependent_of_undirectedCycle
        (P := P) (x := x) (R := R) (F := F) (G := G)
        (by
          intro u v
          simpa [F, G] using
            (supportedGraphAdj_iff_existsUniqueArc
              (P := P) (x := x) (R := R) hlinR (u := u) (v := v)))
        rfl ⟨u, q, hqcycle⟩ hlinR

/-- Every basic optimal solution of the unit-flow shortest-path program is the arc indicator of
a shortest simple `s,t`-path. -/
theorem ShortestPathLinearProgram.IsBasicOptimalSolution.isCharacteristicVectorOfShortestStPath
    [Fintype V]
    (P : ShortestPathLinearProgram V A)
    {x : A → ℝ}
    (hx : P.IsBasicOptimalSolution x) :
    P.IsCharacteristicVectorOfShortestStPath x := by
  classical
  have hst : P.s ≠ P.t :=
    ShortestPathLinearProgram.IsFeasible.source_ne_sink (P := P) (x := x) hx.2.1
  -- a directed walk whose arcs stay in the support of `x` induces an
  -- undirected walk in the support graph with the same visited-vertex list.
  have exists_supportGraphWalk_of_supportedDirectedWalk :
      ∀ {R : Finset (Fin (Fintype.card V))}
        {F : Finset A} {G : SimpleGraph V},
        (∀ {a : A}, x a ≠ 0 → G.Adj (P.tail a) (P.head a)) →
        ∀ {u v : V} {p : List A},
          P.IsDirectedWalkFromTo u v p →
          (∀ a ∈ p.toFinset, x a ≠ 0) →
          ∃ q : G.Walk u v,
            q.length = p.length ∧
              q.support = P.walkVerticesFrom u p := by
    intro R F G hArcAdj
    intro u v p
    induction p generalizing u with
    | nil =>
        intro hp hsupp
        subst hp
        refine ⟨SimpleGraph.Walk.nil, rfl, ?_⟩
        simp [ShortestPathLinearProgram.walkVerticesFrom]
    | cons a p ih =>
        intro hp hsupp
        rcases hp with ⟨hau, hpTail⟩
        have ha : x a ≠ 0 := hsupp a (by simp)
        have hadj : G.Adj u (P.head a) := by
          simpa [hau] using hArcAdj ha
        have hsuppTail : ∀ b ∈ p.toFinset, x b ≠ 0 := by
          intro b hb
          exact hsupp b (by simpa using List.mem_cons_of_mem a (List.mem_toFinset.mp hb))
        rcases ih hpTail hsuppTail with ⟨q, hqlen, hqsupp⟩
        refine ⟨SimpleGraph.Walk.cons hadj q, by simpa [SimpleGraph.Walk.length_cons] using congrArg Nat.succ hqlen, ?_⟩
        simp [SimpleGraph.Walk.support_cons, ShortestPathLinearProgram.walkVerticesFrom, hqsupp]
  -- in an acyclic support graph, a supported directed circuit would force
  -- two distinct undirected `u,v` paths, so it cannot occur.
  have supportedCircuit_contradicts_acyclicSupport :
      ∀ {R : Finset (Fin (Fintype.card V))}
        {F : Finset A} {G : SimpleGraph V},
        (∀ {u v : V}, G.Adj u v ↔
          u ≠ v ∧ ∃! a,
            a ∈ F ∧ ((P.tail a = u ∧ P.head a = v) ∨ (P.tail a = v ∧ P.head a = u))) →
        F = Finset.univ.filter (fun a ↦ x a ≠ 0) →
        (∀ {a : A}, x a ≠ 0 → G.Adj (P.tail a) (P.head a)) →
        G.IsAcyclic →
        ∀ {c : List A},
          P.IsCircuit c →
          (∀ a ∈ c.toFinset, x a ≠ 0) →
          False := by
    intro R F G hAdj hF hArcAdj hacyc c hc hsupp
    rcases hc with ⟨hcne, u, hwalk, htailNodup⟩
    cases c with
    | nil =>
        exact (hcne rfl).elim
    | cons a p =>
        rcases hwalk with ⟨hau, hpTail⟩
        have ha : x a ≠ 0 := hsupp a (by simp)
        have hadj : G.Adj u (P.head a) := by
          simpa [hau] using hArcAdj ha
        have hsuppTail : ∀ b ∈ p.toFinset, x b ≠ 0 := by
          intro b hb
          exact hsupp b (by simpa using List.mem_cons_of_mem a (List.mem_toFinset.mp hb))
        have htailPathNodup : (P.walkVerticesFrom (P.head a) p).Nodup := by
          simpa [ShortestPathLinearProgram.walkVerticesFrom] using htailNodup
        rcases exists_supportGraphWalk_of_supportedDirectedWalk
            (R := R) (F := F) (G := G) hArcAdj hpTail hsuppTail with ⟨q, hqlen, hqsupp⟩
        have hqPath : q.IsPath := by
          apply SimpleGraph.Walk.IsPath.mk'
          rw [hqsupp]
          simpa using htailPathNodup
        let qrevPath : G.Path u (P.head a) := ⟨q.reverse, by simpa using hqPath.reverse⟩
        have hpathEq : SimpleGraph.Path.singleton hadj = qrevPath := by
          exact (hacyc.subsingleton_path _ _).elim _ _
        have hqrevLen : q.reverse.length = 1 := by
          have hpathLenEq := congrArg (fun r : G.Path u (P.head a) ↦ (r : G.Walk u (P.head a)).length)
            hpathEq.symm
          simpa [qrevPath, SimpleGraph.Path.singleton] using hpathLenEq
        have hqLenOne : q.length = 1 := by
          simpa [SimpleGraph.Walk.length_reverse] using hqrevLen
        have hpLenOne : p.length = 1 := by
          simpa [hqlen] using hqLenOne
        cases p with
        | nil =>
            simp at hpLenOne
        | cons b p' =>
            have hp'Nil : p' = [] := by
              cases p' with
              | nil => rfl
              | cons c p'' =>
                  simp at hpLenOne
            subst hp'Nil
            rcases hpTail with ⟨hbu, hpEnd⟩
            subst hpEnd
            have hb : x b ≠ 0 := hsuppTail b (by simp)
            have hF_a : a ∈ F := by
              rw [hF]
              simp [ha]
            have hF_b : b ∈ F := by
              rw [hF]
              simp [hb]
            have hadjTail : G.Adj (P.tail a) (P.head a) := by
              simpa [hau] using hadj
            rcases (hAdj (u := P.tail a) (v := P.head a)).1 hadjTail with
              ⟨huneq, ⟨e, he, heuniq⟩⟩
            have haEq : a = e := heuniq a ⟨hF_a, Or.inl ⟨rfl, rfl⟩⟩
            have hbEq : b = e := heuniq b ⟨hF_b, Or.inr ⟨hbu, hau.symm⟩⟩
            have hab : a = b := haEq.trans hbEq.symm
            have hloop : P.tail a = P.head a := by
              simpa [hau, hab, hbu]
            exact huneq (by simpa [hau] using hloop)
  -- a supported `s,t`-path induces a `SimpleGraph.Path` in the acyclic
  -- support graph with the same visited vertices.
  have supportedStPath_to_supportGraphPath :
      ∀ {R : Finset (Fin (Fintype.card V))}
        {F : Finset A} {G : SimpleGraph V},
        (∀ {a : A}, x a ≠ 0 → G.Adj (P.tail a) (P.head a)) →
        ∀ {p : List A},
          P.IsStPath p →
          (∀ a ∈ p.toFinset, x a ≠ 0) →
          ∃ q : G.Path P.s P.t,
            (q : G.Walk P.s P.t).support = P.walkVerticesFrom P.s p := by
    intro R F G hArcAdj p hp hsupp
    rcases exists_supportGraphWalk_of_supportedDirectedWalk
        (R := R) (F := F) (G := G) hArcAdj hp.1 hsupp with ⟨q, _, hqsupp⟩
    have hqPath : q.IsPath := by
      apply SimpleGraph.Walk.IsPath.mk'
      rw [hqsupp]
      simpa using hp.2
    exact ⟨⟨q, hqPath⟩, hqsupp⟩
  -- in the support graph with a unique supported arc on each undirected
  -- edge, a directed walk is determined by its visited-vertex list.
  have supportedDirectedWalk_eq_of_walkVertices_eq :
      ∀ {R : Finset (Fin (Fintype.card V))}
        {F : Finset A} {G : SimpleGraph V},
        (∀ {u v : V}, G.Adj u v ↔
          u ≠ v ∧ ∃! a,
            a ∈ F ∧ ((P.tail a = u ∧ P.head a = v) ∨ (P.tail a = v ∧ P.head a = u))) →
        F = Finset.univ.filter (fun a ↦ x a ≠ 0) →
        (∀ {a : A}, x a ≠ 0 → G.Adj (P.tail a) (P.head a)) →
        ∀ {u v : V} {p q : List A},
          P.IsDirectedWalkFromTo u v p →
          P.IsDirectedWalkFromTo u v q →
          P.walkVerticesFrom u p = P.walkVerticesFrom u q →
          (∀ a ∈ p.toFinset, x a ≠ 0) →
          (∀ a ∈ q.toFinset, x a ≠ 0) →
          p = q := by
    intro R F G hAdj hF hArcAdj
    intro u v p
    induction p generalizing u v with
    | nil =>
        intro q hp hq hverts hsuppp hsuppq
        cases q with
        | nil => rfl
        | cons b q =>
            have htail := congrArg List.tail hverts
            cases q with
            | nil =>
                simp [ShortestPathLinearProgram.walkVerticesFrom] at htail
            | cons c q' =>
                simp [ShortestPathLinearProgram.walkVerticesFrom] at htail
    | cons a p ih =>
        intro q hp hq hverts hsuppp hsuppq
        rcases hp with ⟨hau, hpTail⟩
        cases q with
        | nil =>
            have htail := congrArg List.tail hverts
            cases p with
            | nil =>
                simp [ShortestPathLinearProgram.walkVerticesFrom] at htail
            | cons c p' =>
                simp [ShortestPathLinearProgram.walkVerticesFrom] at htail
        | cons b q =>
            rcases hq with ⟨hbu, hqTail⟩
            have ha : x a ≠ 0 := hsuppp a (by simp)
            have hb : x b ≠ 0 := hsuppq b (by simp)
            have hadj : G.Adj u (P.head a) := by
              simpa [hau] using hArcAdj ha
            have hvertsTail :
                P.walkVerticesFrom (P.head a) p = P.walkVerticesFrom (P.head b) q := by
              simpa [ShortestPathLinearProgram.walkVerticesFrom] using congrArg List.tail hverts
            have hheadEq : P.head a = P.head b := by
              have hvertsHeads :
                  (a :: p).map P.head = (b :: q).map P.head := by
                simpa [walkVerticesFrom_eq_start_cons_map_head P] using congrArg List.tail hverts
              have htmp := hvertsHeads
              simp at htmp
              exact htmp.1
            rcases (hAdj (u := u) (v := P.head a)).1 hadj with ⟨hneq, ⟨e, he, heuniq⟩⟩
            have hFa : a ∈ F := by
              rw [hF]
              simp [ha]
            have hFb : b ∈ F := by
              rw [hF]
              simp [hb]
            have haEq : a = e := heuniq a ⟨hFa, Or.inl ⟨hau, rfl⟩⟩
            have hbEq : b = e := by
              apply heuniq
              refine ⟨hFb, Or.inl ?_⟩
              exact ⟨hbu, hheadEq.symm⟩
            have hab : a = b := haEq.trans hbEq.symm
            subst hab
            have hsupppTail : ∀ c ∈ p.toFinset, x c ≠ 0 := by
              intro c hc
              exact hsuppp c (by simpa using List.mem_cons_of_mem a (List.mem_toFinset.mp hc))
            have hsuppqTail : ∀ c ∈ q.toFinset, x c ≠ 0 := by
              intro c hc
              exact hsuppq c (by simpa using List.mem_cons_of_mem a (List.mem_toFinset.mp hc))
            have hvertsTail' :
                P.walkVerticesFrom (P.head a) p = P.walkVerticesFrom (P.head a) q := by
              simpa [hheadEq] using hvertsTail
            have htailEq :=
              ih hpTail hqTail hvertsTail' hsupppTail hsuppqTail
            simp [htailEq]
  -- two supported `s,t`-paths in the same acyclic support graph have the
  -- same characteristic vector.
  have supportedStPath_characteristic_eq_of_acyclicSupport :
      ∀ {R : Finset (Fin (Fintype.card V))}
        {F : Finset A} {G : SimpleGraph V},
        (∀ {u v : V}, G.Adj u v ↔
          u ≠ v ∧ ∃! a,
            a ∈ F ∧ ((P.tail a = u ∧ P.head a = v) ∨ (P.tail a = v ∧ P.head a = u))) →
        F = Finset.univ.filter (fun a ↦ x a ≠ 0) →
        (∀ {a : A}, x a ≠ 0 → G.Adj (P.tail a) (P.head a)) →
        G.IsAcyclic →
        ∀ {p q : List A},
          P.IsStPath p →
          P.IsStPath q →
          (∀ a ∈ p.toFinset, x a ≠ 0) →
          (∀ a ∈ q.toFinset, x a ≠ 0) →
          NetworkFlow.circuitCharacteristicVector p.toFinset =
            NetworkFlow.circuitCharacteristicVector q.toFinset := by
    intro R F G hAdj hF hArcAdj hacyc p q hp hq hsuppp hsuppq
    rcases supportedStPath_to_supportGraphPath
        (R := R) (F := F) (G := G) hArcAdj hp hsuppp with ⟨ppath, hppath⟩
    rcases supportedStPath_to_supportGraphPath
        (R := R) (F := F) (G := G) hArcAdj hq hsuppq with ⟨qpath, hqpath⟩
    have hpathEq : ppath = qpath := (hacyc.subsingleton_path _ _).elim _ _
    have hverts :
        P.walkVerticesFrom P.s p = P.walkVerticesFrom P.s q := by
      have hsupportEq :
          ((ppath : G.Walk P.s P.t).support) =
            ((qpath : G.Walk P.s P.t).support) := by
        exact congrArg (fun r : G.Path P.s P.t ↦ ((r : G.Walk P.s P.t).support)) hpathEq
      simpa [hppath, hqpath] using hsupportEq
    have hpqEq :
        p = q :=
      supportedDirectedWalk_eq_of_walkVertices_eq
        (R := R) (F := F) (G := G) hAdj hF hArcAdj hp.1 hq.1 hverts hsuppp hsuppq
    simpa [hpqEq]
  -- a feasible unit flow whose positive support stays inside the acyclic
  -- support graph of `x` must already be a single supported `s,t`-path indicator.
  have acyclicSupportedFeasible_eq_characteristic :
      ∀ {R : Finset (Fin (Fintype.card V))}
        {F : Finset A} {G : SimpleGraph V},
        (∀ {u v : V}, G.Adj u v ↔
          u ≠ v ∧ ∃! a,
            a ∈ F ∧ ((P.tail a = u ∧ P.head a = v) ∨ (P.tail a = v ∧ P.head a = u))) →
        F = Finset.univ.filter (fun a ↦ x a ≠ 0) →
        (∀ {a : A}, x a ≠ 0 → G.Adj (P.tail a) (P.head a)) →
        G.IsAcyclic →
        ∀ {y : A → ℝ},
          P.IsFeasible y →
          (∀ a, 0 < y a → x a ≠ 0) →
          ∃ p : List A, P.IsStPath p ∧ y = NetworkFlow.circuitCharacteristicVector p.toFinset := by
    intro R F G hAdj hF hArcAdj hacyc
    have hmain :
        ∀ n, ∀ y : A → ℝ,
          (positiveSupport y).card = n →
          P.IsFeasible y →
          (∀ a, 0 < y a → x a ≠ 0) →
          ∃ p : List A, P.IsStPath p ∧ y = NetworkFlow.circuitCharacteristicVector p.toFinset := by
      intro n
      refine Nat.strong_induction_on n ?_
      intro n ih y hycard hy hsub
      rcases positiveSupportPathOrCircuit P hy with hcir | hpath
      · rcases hcir with ⟨c, hc, hcpos⟩
        exact False.elim <|
          supportedCircuit_contradicts_acyclicSupport
            (R := R) (F := F) (G := G) hAdj hF hArcAdj hacyc hc
            (fun a ha ↦ hsub a (hcpos a ha))
      · rcases hpath with ⟨p, hp, hposp⟩
        have hpNodup : p.Nodup :=
          directedWalk_nodup_of_verticesNodup P hp.1 hp.2
        have hpne : p ≠ [] := by
          intro hnil
          have : P.s = P.t := by
            simpa [ShortestPathLinearProgram.IsStPath, ShortestPathLinearProgram.IsStWalk,
              ShortestPathLinearProgram.IsDirectedWalkFromTo, hnil] using hp.1
          exact hst this
        have hpToFinsetNonempty : p.toFinset.Nonempty := by
          rcases List.ne_nil_iff_exists_cons.mp hpne with ⟨a, q, rfl⟩
          exact ⟨a, by simp⟩
        rcases Finset.exists_min_image p.toFinset y hpToFinsetNonempty with
          ⟨a₀, ha₀, hmin⟩
        let μ : ℝ := min (1 : ℝ) (y a₀)
        have hμpos : 0 < μ := by
          have ha₀pos : 0 < y a₀ := hposp a₀ ha₀
          dsimp [μ]
          exact lt_min (by norm_num) ha₀pos
        have hμle : μ ≤ 1 := by
          dsimp [μ]
          exact min_le_left _ _
        have hbound : ∀ a ∈ p.toFinset, μ ≤ y a := by
          intro a ha
          exact le_trans (by simpa [μ] using (min_le_right (1 : ℝ) (y a₀))) (hmin a ha)
        by_cases hμone : μ = 1
        · have hdom : NetworkFlow.circuitCharacteristicVector p.toFinset ≤ y := by
            intro a
            by_cases ha : a ∈ p.toFinset
            · have hya : 1 ≤ y a := by
                calc
                  (1 : ℝ) = μ := by simpa [hμone]
                  _ ≤ y a := hbound a ha
              simpa [NetworkFlow.circuitCharacteristicVector_apply, ha] using hya
            · have hya : 0 ≤ y a := hy.1.nonneg a
              simpa [NetworkFlow.circuitCharacteristicVector_apply, ha] using hya
          let z : A → ℝ := y - NetworkFlow.circuitCharacteristicVector p.toFinset
          have hzCir : NetworkFlow.IsCirculation P.tail P.head z := by
            simpa [z] using feasibleResidual_isCirculation_of_stPathSub P hy hp hdom
          have hzSub : ∀ a, 0 < z a → x a ≠ 0 := by
            intro a hza
            have hya : 0 < y a := by
              by_cases ha : a ∈ p.toFinset
              · have hχ : NetworkFlow.circuitCharacteristicVector p.toFinset a = 1 := by
                  simp [NetworkFlow.circuitCharacteristicVector_apply, ha]
                have : y a = z a + 1 := by
                  simp [z, Pi.sub_apply, hχ]
                linarith
              · have hχ : NetworkFlow.circuitCharacteristicVector p.toFinset a = 0 := by
                  simp [NetworkFlow.circuitCharacteristicVector_apply, ha]
                simpa [z, Pi.sub_apply, hχ] using hza
            exact hsub a hya
          have hzZero : z = 0 := by
            by_contra hzero
            have hposz : ∃ a, 0 < z a := by
              by_contra hnotpos
              apply hzero
              ext a
              have hnonneg : 0 ≤ z a := hzCir.nonneg a
              have hnot : ¬ 0 < z a := by
                intro hlt
                exact hnotpos ⟨a, hlt⟩
              have hnonpos : z a ≤ 0 := le_of_not_gt hnot
              exact le_antisymm hnonpos hnonneg
            rcases positiveSupportCircuit_of_circulation P hzCir hposz with ⟨c, hc, hcpos⟩
            exact
              supportedCircuit_contradicts_acyclicSupport
                (R := R) (F := F) (G := G) hAdj hF hArcAdj hacyc hc
                (fun a ha ↦ hzSub a (hcpos a ha))
          refine ⟨p, hp, ?_⟩
          ext a
          have hzAt := congrFun hzZero a
          change y a - NetworkFlow.circuitCharacteristicVector p.toFinset a = 0 at hzAt
          exact sub_eq_zero.mp hzAt
        · have hμlt : μ < 1 := lt_of_le_of_ne hμle hμone
          let y' : A → ℝ := (1 / (1 - μ)) • (y - μ • NetworkFlow.circuitCharacteristicVector p.toFinset)
          have hy' : P.IsFeasible y' := by
            simpa [y'] using
              normalizedResidual_isFeasible_of_stPathSub P hy hp (le_of_lt hμpos) hμlt hbound
          have hμeq : μ = y a₀ := by
            dsimp [μ]
            by_cases ha₀le : y a₀ ≤ 1
            · rw [min_eq_right ha₀le]
            · have hone_lt : 1 < y a₀ := lt_of_not_ge ha₀le
              have : μ = 1 := by
                dsimp [μ]
                rw [min_eq_left (le_of_lt hone_lt)]
              exact False.elim (hμone this)
          have hwalk :
              walkArcVector p = NetworkFlow.circuitCharacteristicVector p.toFinset :=
            walkArcVector_eq_characteristic_of_nodup hpNodup
          have hshrinkRaw :
              (positiveSupport (y - μ • NetworkFlow.circuitCharacteristicVector p.toFinset)).card <
                (positiveSupport y).card := by
            simpa [hwalk] using
              positiveSupport_card_lt_of_sub_smul_walkArcVector
                (z := y) (p := p) hpNodup hμpos hbound ⟨a₀, ha₀, hμeq.symm⟩
          have hscalePos : 0 < 1 / (1 - μ) := by
            have hone_sub_pos : 0 < 1 - μ := by linarith
            positivity
          have hy'Sub : ∀ a, 0 < y' a → x a ≠ 0 := by
            intro a hya'
            have hresPos : 0 < (y - μ • NetworkFlow.circuitCharacteristicVector p.toFinset) a := by
              have hscale : 0 < 1 / (1 - μ) := hscalePos
              have : y' a = (1 / (1 - μ)) * (y - μ • NetworkFlow.circuitCharacteristicVector p.toFinset) a := by
                simp [y', Pi.smul_apply]
              rw [this] at hya'
              exact (mul_pos_iff_of_pos_left hscale).1 hya'
            have hya : 0 < y a := by
              by_cases ha : a ∈ p.toFinset
              · have hχ : NetworkFlow.circuitCharacteristicVector p.toFinset a = 1 := by
                  simp [NetworkFlow.circuitCharacteristicVector_apply, ha]
                have : y a = (y - μ • NetworkFlow.circuitCharacteristicVector p.toFinset) a + μ := by
                  simp [Pi.sub_apply, Pi.smul_apply, hχ]
                linarith
              · have hχ : NetworkFlow.circuitCharacteristicVector p.toFinset a = 0 := by
                  simp [NetworkFlow.circuitCharacteristicVector_apply, ha]
                simpa [Pi.sub_apply, Pi.smul_apply, hχ] using hresPos
            exact hsub a hya
          have hcardlt :
              (positiveSupport y').card < n := by
            have hscaled :
                positiveSupport y' =
                  positiveSupport (y - μ • NetworkFlow.circuitCharacteristicVector p.toFinset) := by
              simpa [y'] using
                positiveSupport_smul_of_pos
                  (x := y - μ • NetworkFlow.circuitCharacteristicVector p.toFinset) hscalePos
            rw [hscaled]
            simpa [hycard] using hshrinkRaw
          rcases ih (positiveSupport y').card hcardlt y' rfl hy' hy'Sub with
            ⟨q, hq, hy'Eq⟩
          have hqSupp : ∀ a ∈ q.toFinset, x a ≠ 0 := by
            intro a ha
            have hya' : 0 < y' a := by
              rw [hy'Eq]
              simp [NetworkFlow.circuitCharacteristicVector_apply, ha]
            exact hy'Sub a hya'
          have hpSupp : ∀ a ∈ p.toFinset, x a ≠ 0 := by
            intro a ha
            exact hsub a (hposp a ha)
          have hpathsEq :
              NetworkFlow.circuitCharacteristicVector q.toFinset =
                NetworkFlow.circuitCharacteristicVector p.toFinset := by
            exact
              supportedStPath_characteristic_eq_of_acyclicSupport
                (R := R) (F := F) (G := G) hAdj hF hArcAdj hacyc hq hp hqSupp hpSupp
          have hwDecomp :
              y = μ • NetworkFlow.circuitCharacteristicVector p.toFinset + (1 - μ) • y' := by
            ext a
            have hone_sub_ne : 1 - μ ≠ 0 := by linarith
            simp [y', Pi.smul_apply, Pi.sub_apply]
            field_simp [hone_sub_ne]
            ring
          refine ⟨p, hp, ?_⟩
          rw [hwDecomp, hy'Eq, hpathsEq]
          ext a
          by_cases ha : a ∈ p.toFinset
          · simp [Pi.smul_apply, NetworkFlow.circuitCharacteristicVector_apply, ha]
          · simp [Pi.smul_apply, NetworkFlow.circuitCharacteristicVector_apply, ha]
    intro y hy hsub
    exact hmain (positiveSupport y).card y rfl hy hsub
  have hrecover :
      ∃ p : List A, P.IsStPath p ∧ x = NetworkFlow.circuitCharacteristicVector p.toFinset := by
    rcases basicOptimal_supportGraphAcyclic (P := P) (x := x) hx with
      ⟨R, F, G, hF, _, hAdj, hArcAdj, hacyc⟩
    -- With the support graph now known to be acyclic, the remaining feasible-flow mass can only
    -- move along one supported `s,t`-path; every alternative would create a supported circuit.
    have hxsub : ∀ a, 0 < x a → x a ≠ 0 := by
      intro a hxa
      exact ne_of_gt hxa
    exact
      acyclicSupportedFeasible_eq_characteristic
        (R := R) (F := F) (G := G) hAdj hF hArcAdj hacyc hx.2.1 hxsub
  rcases hrecover with ⟨p, hp, hxeq⟩
  refine ⟨p, ?_, hxeq⟩
  exact isShortestStPath_of_optimal_characteristic P hx.2 hp hxeq

end ShortestPathLP
