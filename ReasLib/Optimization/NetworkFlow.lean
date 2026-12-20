/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Directed network flows and circulations

Tail and head maps index arcs in a directed network. The module defines
incoming and outgoing sums and the circulation cone of nonnegative arc
vectors whose incoming and outgoing flows agree at each vertex. It also
defines circuits and their characteristic vectors, and proves that a
simple circuit has exactly one entering and one leaving arc at each
incident vertex.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 4.3.
-/

open scoped BigOperators

noncomputable section

universe u v w

public section

namespace NetworkFlow

variable {N : Type u} {A : Type v} {M : Type w} [Fintype A] [AddCommMonoid M]

/-- The finite set of arcs entering the vertex `v`. -/
@[expose]
def incomingArcs (head : A → N) (v : N) : Finset A :=
  let _ : DecidableEq A := Classical.decEq A
  let _ : DecidableEq N := Classical.decEq N
  Finset.univ.filter fun a ↦ head a = v

/-- The finite set of arcs leaving the vertex `v`. -/
@[expose]
def outgoingArcs (tail : A → N) (v : N) : Finset A :=
  let _ : DecidableEq A := Classical.decEq A
  let _ : DecidableEq N := Classical.decEq N
  Finset.univ.filter fun a ↦ tail a = v

/-- An arc is in the incoming fiber of `v` exactly when its head is `v`. -/
@[simp] theorem mem_incomingArcs_iff {head : A → N} {v : N} {e : A} :
    e ∈ incomingArcs head v ↔ head e = v := by
  classical
  simp [incomingArcs]

/-- An arc is in the outgoing fiber of `v` exactly when its tail is `v`. -/
@[simp] theorem mem_outgoingArcs_iff {tail : A → N} {v : N} {e : A} :
    e ∈ outgoingArcs tail v ↔ tail e = v := by
  classical
  simp [outgoingArcs]

/-- The total flow on arcs entering the vertex `v`. -/
@[expose]
def incoming (head : A → N) (x : A → M) (v : N) : M :=
  Finset.sum (NetworkFlow.incomingArcs head v) x

/-- The total flow on arcs leaving the vertex `v`. -/
@[expose]
def outgoing (tail : A → N) (x : A → M) (v : N) : M :=
  Finset.sum (NetworkFlow.outgoingArcs tail v) x

/-- `NetworkFlow.incoming` is the sum over the incoming arc fiber of `v`. -/
theorem incoming_def (head : A → N) (x : A → M) (v : N) :
    NetworkFlow.incoming head x v = Finset.sum (NetworkFlow.incomingArcs head v) x := rfl

/-- `NetworkFlow.outgoing` is the sum over the outgoing arc fiber of `v`. -/
theorem outgoing_def (tail : A → N) (x : A → M) (v : N) :
    NetworkFlow.outgoing tail x v = Finset.sum (NetworkFlow.outgoingArcs tail v) x := rfl

/-- If a real-valued flow vanishes off `C`, its incoming flow at `v` is the sum over the arcs
of `C` entering `v`. -/
theorem incoming_eq_sum_filter_of_eq_zero_offSupport
    [DecidableEq N] {head : A → N} {C : Finset A} {x : A → ℝ}
    (hsupp : ∀ a, a ∉ C → x a = 0) (v : N) :
    incoming head x v = Finset.sum (C.filter fun a ↦ head a = v) x := by
  rw [incoming_def]
  symm
  refine Finset.sum_subset (fun a ha ↦ mem_incomingArcs_iff.mpr (Finset.mem_filter.mp ha).2) ?_
  intro a ha hnot
  exact hsupp a fun haC ↦ hnot (Finset.mem_filter.mpr ⟨haC, mem_incomingArcs_iff.mp ha⟩)

/-- If a real-valued flow vanishes off `C`, its outgoing flow at `v` is the sum over the arcs
of `C` leaving `v`. -/
theorem outgoing_eq_sum_filter_of_eq_zero_offSupport
    [DecidableEq N] {tail : A → N} {C : Finset A} {x : A → ℝ}
    (hsupp : ∀ a, a ∉ C → x a = 0) (v : N) :
    outgoing tail x v = Finset.sum (C.filter fun a ↦ tail a = v) x := by
  rw [outgoing_def]
  symm
  refine Finset.sum_subset (fun a ha ↦ mem_outgoingArcs_iff.mpr (Finset.mem_filter.mp ha).2) ?_
  intro a ha hnot
  exact hsupp a fun haC ↦ hnot (Finset.mem_filter.mpr ⟨haC, mem_outgoingArcs_iff.mp ha⟩)

end NetworkFlow

namespace NetworkFlow

variable {N : Type u} {A : Type v}

/-- The finite digraph induced by an arc set, with adjacency given by endpoint maps. -/
def arcInducedDigraph (tail head : A → N) (C : Finset A) : Digraph N :=
  let _ : DecidableEq A := Classical.decEq A
  { Adj := fun u v ↦ ∃ a ∈ C, tail a = u ∧ head a = v }

/-- Adjacency in `arcInducedDigraph` is witnessed by an arc with the prescribed endpoints. -/
theorem arcInducedDigraph_adj_iff (tail head : A → N) (C : Finset A) (u v : N) :
    (arcInducedDigraph tail head C).Adj u v ↔ ∃ a ∈ C, tail a = u ∧ head a = v := by
  rfl

/-- The number of arcs in `C` entering a vertex. -/
noncomputable def incomingArcCount (head : A → N) (C : Finset A) (v : N) : ℕ :=
  let _ : DecidableEq N := Classical.decEq N
  (C.filter fun a ↦ head a = v).card

/-- The number of arcs in `C` leaving a vertex. -/
noncomputable def outgoingArcCount (tail : A → N) (C : Finset A) (v : N) : ℕ :=
  let _ : DecidableEq N := Classical.decEq N
  (C.filter fun a ↦ tail a = v).card

/-- The number of arcs of `C` entering `v` is the cardinality of the corresponding filter. -/
theorem incomingArcCount_eq_card_filter [DecidableEq N]
    (head : A → N) (C : Finset A) (v : N) :
    incomingArcCount head C v = (C.filter fun a ↦ head a = v).card := by
  unfold incomingArcCount
  apply congrArg Finset.card
  exact Finset.ext (fun a ↦ by simp only [Finset.mem_filter])

/-- The number of arcs of `C` leaving `v` is the cardinality of the corresponding filter. -/
theorem outgoingArcCount_eq_card_filter [DecidableEq N]
    (tail : A → N) (C : Finset A) (v : N) :
    outgoingArcCount tail C v = (C.filter fun a ↦ tail a = v).card := by
  unfold outgoingArcCount
  apply congrArg Finset.card
  exact Finset.ext (fun a ↦ by simp only [Finset.mem_filter])

/-- The set of vertices incident to an arc of `C`. -/
def circuitVertexSet (tail head : A → N) (C : Finset A) : Set N :=
  {v | ∃ a ∈ C, tail a = v ∨ head a = v}

/-- Membership in `circuitVertexSet` is witnessed by an incident arc. -/
theorem mem_circuitVertexSet_iff (tail head : A → N) (C : Finset A) (v : N) :
    v ∈ circuitVertexSet tail head C ↔ ∃ a ∈ C, tail a = v ∨ head a = v := by
  rfl

/-- The finite set of vertices incident to an arc of `C`. -/
noncomputable def circuitVertices (tail head : A → N) (C : Finset A) : Finset N :=
  let _ : DecidableEq N := Classical.decEq N
  C.image tail ∪ C.image head

/-- The finite incident-vertex representation agrees with `circuitVertexSet`. -/
theorem mem_circuitVertices_iff (tail head : A → N) (C : Finset A) (v : N) :
    v ∈ circuitVertices tail head C ↔ v ∈ circuitVertexSet tail head C := by
  classical
  constructor
  · intro hv
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_image.mp hv with ⟨a, haC, htail⟩
      exact ⟨a, haC, Or.inl htail⟩
    · rcases Finset.mem_image.mp hv with ⟨a, haC, hhead⟩
      exact ⟨a, haC, Or.inr hhead⟩
  · rintro ⟨a, haC, htail | hhead⟩
    · exact Finset.mem_union.mpr <| Or.inl <| Finset.mem_image.mpr ⟨a, haC, htail⟩
    · exact Finset.mem_union.mpr <| Or.inr <| Finset.mem_image.mpr ⟨a, haC, hhead⟩

/-- The characteristic vector of an arc set. -/
noncomputable def circuitCharacteristicVector (C : Finset A) : A → ℝ :=
  let _ : DecidableEq A := Classical.decEq A
  fun a ↦ if a ∈ C then 1 else 0

/-- Pointwise values of `circuitCharacteristicVector`. -/
theorem circuitCharacteristicVector_apply [DecidableEq A] (C : Finset A) (a : A) :
    circuitCharacteristicVector C a = if a ∈ C then 1 else 0 := by
  classical
  by_cases ha : a ∈ C <;> simp [circuitCharacteristicVector, ha]

open scoped Classical in
/-- The characteristic vector of the arcs in a list is one at each arc that occurs in the
list and zero elsewhere. -/
@[simp] theorem circuitCharacteristicVector_toFinset_apply (p : List A) (a : A) :
    circuitCharacteristicVector p.toFinset a = if a ∈ p then 1 else 0 := by
  simp only [circuitCharacteristicVector_apply, List.mem_toFinset]

variable [Fintype A]

/-- A nonnegative flow satisfying conservation at every vertex. -/
@[mk_iff isCirculation_iff]
class IsCirculation (tail head : A → N) (x : A → ℝ) : Prop where
  /-- Incoming and outgoing flow agree at every vertex. -/
  flow_conservation (v : N) : incoming head x v = outgoing tail x v
  /-- The flow is nonnegative on every arc. -/
  nonneg (a : A) : 0 ≤ x a

/-- The set of all circulations for fixed endpoint maps. -/
def circulationCone (tail head : A → N) : Set (A → ℝ) :=
  {x | IsCirculation tail head x}

/-- Membership in `circulationCone` is the circulation condition. -/
theorem mem_circulationCone_iff (tail head : A → N) (x : A → ℝ) :
    x ∈ circulationCone tail head ↔ IsCirculation tail head x := by
  rfl

/-- A connected, balanced finite arc set. -/
@[mk_iff isCircuit_iff]
class IsCircuit (tail head : A → N) (C : Finset A) : Prop where
  /-- The induced underlying graph is connected on incident vertices. -/
  connected :
    ((arcInducedDigraph tail head C).toSimpleGraphInclusive.induce
      (circuitVertexSet tail head C)).Connected
  /-- Every vertex has equal entering and leaving arc counts. -/
  balanced (v : N) : incomingArcCount head C v = outgoingArcCount tail C v

/-- A nonempty connected arc set with exactly one entering and leaving arc at each incident vertex. -/
@[mk_iff isSimpleCircuit_iff]
class IsSimpleCircuit (tail head : A → N) (C : Finset A) : Prop where
  /-- The arc set is nonempty. -/
  nonempty : C.Nonempty
  /-- The induced underlying graph is connected on incident vertices. -/
  connected :
    ((arcInducedDigraph tail head C).toSimpleGraphInclusive.induce
      (circuitVertexSet tail head C)).Connected
  /-- Each incident vertex has one entering and one leaving arc. -/
  one_in_one_out (v : N) (hv : v ∈ circuitVertexSet tail head C) :
    incomingArcCount head C v = 1 ∧ outgoingArcCount tail C v = 1

omit [Fintype A] in
/-- Each incident vertex of a simple circuit has a unique arc entering it in the circuit. -/
theorem IsSimpleCircuit.existsUnique_incomingArc
    {tail head : A → N} {C : Finset A} (hC : IsSimpleCircuit tail head C)
    (v : N) (hv : v ∈ circuitVertexSet tail head C) :
    ∃! a : A, a ∈ C ∧ head a = v := by
  classical
  have hcount := (hC.one_in_one_out v hv).1
  rw [incomingArcCount_eq_card_filter] at hcount
  rcases Finset.card_eq_one.mp hcount with ⟨a, ha⟩
  refine ⟨a, Finset.mem_filter.mp (ha.symm ▸ Finset.mem_singleton_self a), ?_⟩
  intro b hb
  have hb' : b ∈ C.filter (fun a ↦ head a = v) := Finset.mem_filter.mpr hb
  rw [ha] at hb'
  exact Finset.mem_singleton.mp hb'

omit [Fintype A] in
/-- Each incident vertex of a simple circuit has a unique arc leaving it in the circuit. -/
theorem IsSimpleCircuit.existsUnique_outgoingArc
    {tail head : A → N} {C : Finset A} (hC : IsSimpleCircuit tail head C)
    (v : N) (hv : v ∈ circuitVertexSet tail head C) :
    ∃! a : A, a ∈ C ∧ tail a = v := by
  classical
  have hcount := (hC.one_in_one_out v hv).2
  rw [outgoingArcCount_eq_card_filter] at hcount
  rcases Finset.card_eq_one.mp hcount with ⟨a, ha⟩
  refine ⟨a, Finset.mem_filter.mp (ha.symm ▸ Finset.mem_singleton_self a), ?_⟩
  intro b hb
  have hb' : b ∈ C.filter (fun a ↦ tail a = v) := Finset.mem_filter.mpr hb
  rw [ha] at hb'
  exact Finset.mem_singleton.mp hb'

/-- At every vertex, a simple circuit has equally many entering and leaving arcs. -/
theorem IsSimpleCircuit.balanced
    {tail head : A → N} {C : Finset A} (hC : IsSimpleCircuit tail head C) (v : N) :
    incomingArcCount head C v = outgoingArcCount tail C v := by
  classical
  by_cases hv : v ∈ circuitVertexSet tail head C
  · rcases hC.one_in_one_out v hv with ⟨hin, hout⟩
    rw [hin, hout]
  · have hin : incomingArcCount head C v = 0 := by
      rw [incomingArcCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a haC hhead
      exact hv ⟨a, haC, Or.inr hhead⟩
    have hout : outgoingArcCount tail C v = 0 := by
      rw [outgoingArcCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a haC htail
      exact hv ⟨a, haC, Or.inl htail⟩
    rw [hin, hout]

/-- Every simple circuit is a circuit. -/
theorem IsSimpleCircuit.isCircuit
    {tail head : A → N} {C : Finset A} (hC : IsSimpleCircuit tail head C) :
    IsCircuit tail head C where
  connected := hC.connected
  balanced := hC.balanced

end NetworkFlow
