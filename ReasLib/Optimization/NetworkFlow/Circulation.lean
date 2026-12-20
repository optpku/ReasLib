/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.NetworkFlow
import ReasLib.Optimization.NetworkFlow.Walk
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Rotate
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith

/-!
# Circulations and simple circuits

The characteristic vector of a simple directed circuit is a nonzero circulation.
Any circulation supported on that circuit is a nonnegative multiple of its
characteristic vector. Every nonzero circulation on a finite arc set contains a
simple circuit in its positive support, and subtracting the minimum flow along
that circuit leaves a circulation with smaller support.

These facts reduce nonnegativity of a linear functional on the circulation cone
to nonnegativity on simple circuit vectors. The module also proves that balance
at all but one vertex implies balance at the remaining vertex.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 4.3.1.
-/

noncomputable section

open scoped BigOperators Matrix

namespace NetworkFlow

/-- Summing an additive commutative monoid-valued function over the tails of a simple
circuit gives the same sum as over its heads. -/
public theorem IsSimpleCircuit.sum_tail_eq_sum_head
    {V A M : Type*} [AddCommMonoid M] {tail head : A → V} {C : Finset A}
    (hC : IsSimpleCircuit tail head C) (f : V → M) :
    (∑ a ∈ C, f (tail a)) = ∑ a ∈ C, f (head a) := by
  classical
  -- The unique leaving and entering arcs identify both endpoint sums with the vertex sum.
  have htail_inj : Set.InjOn tail (↑C : Set A) := by
    intro a ha b hb hab
    have hv := (mem_circuitVertexSet_iff tail head C (tail a)).2 ⟨a, ha, Or.inl rfl⟩
    rcases hC.existsUnique_outgoingArc (tail a) hv with ⟨c, _, huniq⟩
    exact (huniq a ⟨ha, rfl⟩).trans (huniq b ⟨hb, hab.symm⟩).symm
  have hhead_inj : Set.InjOn head (↑C : Set A) := by
    intro a ha b hb hab
    have hv := (mem_circuitVertexSet_iff tail head C (head a)).2 ⟨a, ha, Or.inr rfl⟩
    rcases hC.existsUnique_incomingArc (head a) hv with ⟨c, _, huniq⟩
    exact (huniq a ⟨ha, rfl⟩).trans (huniq b ⟨hb, hab.symm⟩).symm
  have htail_image : C.image tail = circuitVertices tail head C := by
    ext v
    rw [mem_circuitVertices_iff]
    constructor
    · rintro hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, hva⟩
      exact (mem_circuitVertexSet_iff tail head C v).2 ⟨a, ha, Or.inl hva⟩
    · intro hv
      rcases hC.existsUnique_outgoingArc v hv with ⟨a, ha, _⟩
      exact Finset.mem_image.mpr ⟨a, ha.1, ha.2⟩
  have hhead_image : C.image head = circuitVertices tail head C := by
    ext v
    rw [mem_circuitVertices_iff]
    constructor
    · rintro hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, hva⟩
      exact (mem_circuitVertexSet_iff tail head C v).2 ⟨a, ha, Or.inr hva⟩
    · intro hv
      rcases hC.existsUnique_incomingArc v hv with ⟨a, ha, _⟩
      exact Finset.mem_image.mpr ⟨a, ha.1, ha.2⟩
  calc
    (∑ a ∈ C, f (tail a)) = ∑ v ∈ C.image tail, f v := (Finset.sum_image htail_inj).symm
    _ = ∑ v ∈ C.image head, f v := by rw [htail_image, hhead_image]
    _ = ∑ a ∈ C, f (head a) := Finset.sum_image hhead_inj

/-- The outgoing flow of the characteristic vector of `C` equals the number of arcs
of `C` leaving the given vertex. -/
public theorem outgoing_circuitCharacteristicVector_eq_arcCount
    {V A : Type*} [Fintype A] (tail : A → V) (C : Finset A) (v : V) :
    outgoing tail (circuitCharacteristicVector C) v = (outgoingArcCount tail C v : ℝ) := by
  classical
  have hsupp : ∀ a, a ∉ C → circuitCharacteristicVector C a = 0 := by
    intro a ha
    simp [circuitCharacteristicVector_apply, ha]
  rw [outgoing_eq_sum_filter_of_eq_zero_offSupport hsupp, outgoingArcCount_eq_card_filter]
  calc
    _ = ∑ _a ∈ C.filter (fun a ↦ tail a = v), (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [circuitCharacteristicVector_apply, (Finset.mem_filter.mp ha).1]
    _ = _ := by simp

/-- The incoming flow of the characteristic vector of `C` equals the number of arcs
of `C` entering the given vertex. -/
public theorem incoming_circuitCharacteristicVector_eq_arcCount
    {V A : Type*} [Fintype A] (head : A → V) (C : Finset A) (v : V) :
    incoming head (circuitCharacteristicVector C) v = (incomingArcCount head C v : ℝ) := by
  classical
  have hsupp : ∀ a, a ∉ C → circuitCharacteristicVector C a = 0 := by
    intro a ha
    simp [circuitCharacteristicVector_apply, ha]
  rw [incoming_eq_sum_filter_of_eq_zero_offSupport hsupp, incomingArcCount_eq_card_filter]
  calc
    _ = ∑ _a ∈ C.filter (fun a ↦ head a = v), (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [circuitCharacteristicVector_apply, (Finset.mem_filter.mp ha).1]
    _ = _ := by simp

/-- The characteristic vector of a simple circuit is nonzero because it takes value one on
each arc of the nonempty circuit. -/
public theorem IsSimpleCircuit.characteristicVector_ne_zero
    {V A : Type*} {tail head : A → V} {C : Finset A} (hC : IsSimpleCircuit tail head C) :
    circuitCharacteristicVector C ≠ 0 := by
  classical
  rcases hC.nonempty with ⟨a, ha⟩
  intro hzero
  have hva := congrFun hzero a
  simp [circuitCharacteristicVector_apply, ha] at hva

/-- The characteristic vector of a simple circuit lies in the circulation cone. -/
public theorem circuitCharacteristicVector_mem_circulationCone
    {V A : Type*} [Fintype A] {tail head : A → V} {C : Finset A}
    (hC : IsSimpleCircuit tail head C) :
    circuitCharacteristicVector C ∈ circulationCone tail head := by
  classical
  rw [mem_circulationCone_iff, isCirculation_iff]
  refine ⟨?_, ?_⟩
  · intro v
    have hsupp : ∀ a, a ∉ C → circuitCharacteristicVector C a = 0 := by
      intro a ha
      simp [circuitCharacteristicVector_apply, ha]
    rw [incoming_eq_sum_filter_of_eq_zero_offSupport hsupp,
      outgoing_eq_sum_filter_of_eq_zero_offSupport hsupp]
    have hsubset_in : C.filter (fun a ↦ head a = v) ⊆ C := by
      intro a ha
      exact (Finset.mem_filter.mp ha).1
    have hsubset_out : C.filter (fun a ↦ tail a = v) ⊆ C := by
      intro a ha
      exact (Finset.mem_filter.mp ha).1
    have hsum_in :
        Finset.sum (C.filter (fun a ↦ head a = v)) (circuitCharacteristicVector C) =
          ((C.filter (fun a ↦ head a = v)).card : ℝ) := by
      calc
        _ = ∑ _a ∈ C.filter (fun a ↦ head a = v), (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro a ha
          simp [circuitCharacteristicVector_apply, hsubset_in ha]
        _ = _ := by simp
    have hsum_out :
        Finset.sum (C.filter (fun a ↦ tail a = v)) (circuitCharacteristicVector C) =
          ((C.filter (fun a ↦ tail a = v)).card : ℝ) := by
      calc
        _ = ∑ _a ∈ C.filter (fun a ↦ tail a = v), (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro a ha
          simp [circuitCharacteristicVector_apply, hsubset_out ha]
        _ = _ := by simp
    rw [hsum_in, hsum_out]
    have hbalanced := hC.balanced v
    rw [incomingArcCount_eq_card_filter, outgoingArcCount_eq_card_filter] at hbalanced
    exact congrArg (fun n : ℕ ↦ (n : ℝ)) hbalanced
  · intro a
    by_cases ha : a ∈ C
    · simp [circuitCharacteristicVector_apply, ha]
    · simp [circuitCharacteristicVector_apply, ha]

/-- On a digraph with finitely many arcs, a real circulation that vanishes outside the arc set
of a simple circuit is a nonnegative scalar multiple of the circuit's characteristic vector. -/
public theorem eq_nonneg_smul_circuitCharacteristicVector_of_support
    {V A : Type*} [Fintype A] {tail head : A → V} {C : Finset A}
    (hC : IsSimpleCircuit tail head C) {x : A → ℝ}
    (hx : x ∈ circulationCone tail head) (hsupp : ∀ a, a ∉ C → x a = 0) :
    ∃ μ : ℝ, 0 ≤ μ ∧ x = μ • circuitCharacteristicVector C := by
  classical
  rw [mem_circulationCone_iff, isCirculation_iff] at hx
  rcases hx with ⟨hflow, hnonneg⟩
  have hout {v : V} (hv : v ∈ circuitVertexSet tail head C) {a : A}
      (ha : a ∈ C) (htail : tail a = v) : outgoing tail x v = x a := by
    rcases hC.existsUnique_outgoingArc v hv with ⟨b, _, hb⟩
    have hfiber : C.filter (fun e ↦ tail e = v) = {a} := by
      ext e
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun he ↦ (hb e he).trans (hb a ⟨ha, htail⟩).symm,
        fun he ↦ he.symm ▸ ⟨ha, htail⟩⟩
    rw [outgoing_eq_sum_filter_of_eq_zero_offSupport hsupp, hfiber, Finset.sum_singleton]
  have hin {v : V} (hv : v ∈ circuitVertexSet tail head C) {a : A}
      (ha : a ∈ C) (hhead : head a = v) : incoming head x v = x a := by
    rcases hC.existsUnique_incomingArc v hv with ⟨b, _, hb⟩
    have hfiber : C.filter (fun e ↦ head e = v) = {a} := by
      ext e
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun he ↦ (hb e he).trans (hb a ⟨ha, hhead⟩).symm,
        fun he ↦ he.symm ▸ ⟨ha, hhead⟩⟩
    rw [incoming_eq_sum_filter_of_eq_zero_offSupport hsupp, hfiber, Finset.sum_singleton]
  let G := (arcInducedDigraph tail head C).toSimpleGraphInclusive.induce
    (circuitVertexSet tail head C)
  -- Conservation makes outgoing flow agree at the endpoints of each circuit arc.
  have hstep {u v : circuitVertexSet tail head C} {a : A}
      (ha : a ∈ C) (htail : tail a = u.1) (hhead : head a = v.1) :
      outgoing tail x u.1 = outgoing tail x v.1 :=
    (hout u.2 ha htail).trans ((hin v.2 ha hhead).symm.trans (hflow v.1))
  have hadj {u v : circuitVertexSet tail head C} (huv : G.Adj u v) :
      outgoing tail x u.1 = outgoing tail x v.1 := by
    dsimp only [G] at huv
    rw [SimpleGraph.induce_adj, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv
    rcases huv with ⟨_, huv | huv⟩
    · rcases (arcInducedDigraph_adj_iff tail head C u.1 v.1).mp huv with ⟨a, ha, ht, hh⟩
      exact hstep (u := u) (v := v) ha ht hh
    · rcases (arcInducedDigraph_adj_iff tail head C v.1 u.1).mp huv with ⟨a, ha, ht, hh⟩
      exact (hstep (u := v) (v := u) ha ht hh).symm
  have hwalk {u v : circuitVertexSet tail head C} (p : G.Walk u v) :
      outgoing tail x u.1 = outgoing tail x v.1 := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj h).trans ih
  rcases hC.nonempty with ⟨a₀, ha₀⟩
  let tailVertex (a : A) (ha : a ∈ C) : circuitVertexSet tail head C :=
    ⟨tail a, (mem_circuitVertexSet_iff tail head C (tail a)).mpr ⟨a, ha, Or.inl rfl⟩⟩
  refine ⟨x a₀, hnonneg a₀, ?_⟩
  funext a
  by_cases ha : a ∈ C
  · let u := tailVertex a ha
    let v := tailVertex a₀ ha₀
    obtain ⟨p⟩ := hC.connected.preconnected u v
    have hconst := (hout u.2 ha rfl).symm.trans ((hwalk p).trans (hout v.2 ha₀ rfl))
    simpa [Pi.smul_apply, circuitCharacteristicVector_apply, ha] using hconst
  · simp [Pi.smul_apply, circuitCharacteristicVector_apply, ha, hsupp a ha]

/-- Nonnegative scalar multiples preserve circulation-cone membership. -/
public theorem smul_mem_circulationCone
    {V A : Type*} [Fintype A] {tail head : A → V} {x : A → ℝ} {μ : ℝ}
    (hx : x ∈ circulationCone tail head) (hμ : 0 ≤ μ) :
    μ • x ∈ circulationCone tail head := by
  rw [mem_circulationCone_iff, isCirculation_iff] at hx ⊢
  rcases hx with ⟨hflow, hnonneg⟩
  refine ⟨?_, ?_⟩
  · intro v
    calc
      incoming head (μ • x) v = μ * incoming head x v := by
        simp [incoming_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      _ = μ * outgoing tail x v := by
        rw [hflow v]
      _ = outgoing tail (μ • x) v := by
        simp [outgoing_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  · intro a
    simpa [Pi.smul_apply, smul_eq_mul] using mul_nonneg hμ (hnonneg a)

section

variable {V A : Type*}

/-- The tail of the visited-vertex list is exactly the head list of the walk arcs. -/
private theorem walkVerticesFrom_tail_eq_map_head
    {head : A → V} (u : V) (p : List A) :
    (walkVerticesFrom head u p).tail = p.map head := by
  simp [walkVerticesFrom_eq_start_cons_map_head]

/-- Every arc of a walk contributes its tail vertex to the visited-vertex list. -/
private theorem tail_mem_walkVerticesFrom_of_mem
    {tail head : A → V} :
    ∀ {u v : V} {p : List A}, IsDirectedWalkFromTo tail head u v p →
      ∀ {a : A}, a ∈ p → tail a ∈ walkVerticesFrom head u p
  | _, _, [], hwalk, _, hmem => by
      cases hmem
  | u, v, b :: p, hwalk, a, hmem => by
      rcases hwalk with ⟨hbu, hp⟩
      rw [walkVerticesFrom]
      rcases List.mem_cons.mp hmem with rfl | hmemTail
      · simp [hbu]
      · exact List.mem_cons_of_mem _ (tail_mem_walkVerticesFrom_of_mem hp hmemTail)

/-- Every arc of a walk contributes its head vertex to the tail of the visited-vertex list. -/
private theorem head_mem_walkVerticesTail_of_mem
    {head : A → V} (u : V) {p : List A} {a : A} (ha : a ∈ p) :
    head a ∈ (walkVerticesFrom head u p).tail := by
  rw [walkVerticesFrom_tail_eq_map_head]
  exact List.mem_map.mpr ⟨a, ha, rfl⟩

/-- Concatenating directed walks with a matching intermediate endpoint produces the evident longer
walk. -/
private theorem directedWalk_append
    {tail head : A → V} :
    ∀ {u w v : V} {p q : List A},
      IsDirectedWalkFromTo tail head u w p →
        IsDirectedWalkFromTo tail head w v q →
          IsDirectedWalkFromTo tail head u v (p ++ q)
  | _, _, _, [], q, hp, hq => by
      subst hp
      simpa using hq
  | u, w, v, a :: p, q, hp, hq => by
      rcases hp with ⟨hau, hpTail⟩
      exact ⟨hau, directedWalk_append hpTail hq⟩

/-- Splitting a walk at a visited vertex yields compatible prefix and suffix walks. -/
private theorem directedWalk_split_at_visited_vertex
    {tail head : A → V} :
    ∀ {u v w : V} {p : List A}, IsDirectedWalkFromTo tail head u v p →
      w ∈ walkVerticesFrom head u p →
        ∃ p₁ p₂, p = p₁ ++ p₂ ∧
          IsDirectedWalkFromTo tail head u w p₁ ∧
            IsDirectedWalkFromTo tail head w v p₂
  | u, v, w, [], hp, hw => by
      subst hp
      have hwu : w = u := by
        simpa [walkVerticesFrom] using hw
      subst hwu
      refine ⟨[], [], rfl, rfl, rfl⟩
  | u, v, w, a :: p, hp, hw => by
      rcases hp with ⟨hau, hpTail⟩
      rw [walkVerticesFrom] at hw
      rcases List.mem_cons.mp hw with rfl | hwTail
      · refine ⟨[], a :: p, by simp, rfl, ?_⟩
        exact ⟨hau, hpTail⟩
      · rcases directedWalk_split_at_visited_vertex hpTail hwTail with
          ⟨p₁, p₂, hpSplit, hp₁, hp₂⟩
        refine ⟨a :: p₁, p₂, ?_, ?_, hp₂⟩
        · simp [hpSplit]
        · exact ⟨hau, by simpa [hpSplit] using hp₁⟩

/-- Visited vertices of appended walks concatenate as expected. -/
private theorem walkVerticesFrom_append
    {tail head : A → V} :
    ∀ {u w v : V} {p q : List A},
      IsDirectedWalkFromTo tail head u w p →
        IsDirectedWalkFromTo tail head w v q →
          walkVerticesFrom head u (p ++ q) =
            walkVerticesFrom head u p ++ (walkVerticesFrom head w q).tail
  | _, _, _, [], q, hp, hq => by
      subst hp
      cases q with
      | nil =>
          simp [walkVerticesFrom]
      | cons a q =>
          simp [walkVerticesFrom]
  | u, w, v, a :: p, q, hp, hq => by
      rcases hp with ⟨hau, hpTail⟩
      simp [walkVerticesFrom, walkVerticesFrom_append hpTail hq]

/-- The endpoint of a directed walk appears in its visited-vertex list. -/
private theorem terminalVertex_mem_walkVerticesFrom
    {tail head : A → V} :
    ∀ {u v : V} {p : List A}, IsDirectedWalkFromTo tail head u v p →
      v ∈ walkVerticesFrom head u p
  | _, _, [], hp => by
      subst hp
      simp [walkVerticesFrom]
  | u, v, a :: p, hp => by
      rcases hp with ⟨hau, hpTail⟩
      simp [walkVerticesFrom, terminalVertex_mem_walkVerticesFrom hpTail]

/-- If the visited vertices of a walk are nodup, then so are the walk arcs. -/
private theorem directedWalk_nodup_of_verticesNodup
    {tail head : A → V} :
    ∀ {u v : V} {p : List A}, IsDirectedWalkFromTo tail head u v p →
      (walkVerticesFrom head u p).Nodup → p.Nodup
  | _, _, [], _, _ => by
      simp
  | u, v, a :: p, hp, hverts => by
      rcases hp with ⟨hau, hpTail⟩
      rw [walkVerticesFrom] at hverts
      rcases List.nodup_cons.mp hverts with ⟨hu_not_mem, htailVerts⟩
      have hpNodup := directedWalk_nodup_of_verticesNodup hpTail htailVerts
      have ha_not_mem : a ∉ p := by
        intro hmem
        have htailMem : tail a ∈ walkVerticesFrom head (head a) p :=
          tail_mem_walkVerticesFrom_of_mem hpTail hmem
        have huMem : u ∈ walkVerticesFrom head (head a) p := by
          simpa [hau] using htailMem
        exact hu_not_mem huMem
      exact List.nodup_cons.mpr ⟨ha_not_mem, hpNodup⟩

/-- The final arc of a nonempty directed walk is a positive incoming arc at the endpoint whenever
every traversed arc is positive. -/
private theorem exists_positive_incoming_arc_at_walkEndpoint
    {tail head : A → V} {y : A → ℝ} :
    ∀ {u v : V} {p : List A}, IsDirectedWalkFromTo tail head u v p →
      p ≠ [] →
        (∀ b ∈ (@List.toFinset A (Classical.decEq A) p), 0 < y b) →
          ∃ a, a ∈ (@List.toFinset A (Classical.decEq A) p) ∧ head a = v ∧ 0 < y a
  | _, _, [], _, hne, _ => by
      exact False.elim (hne rfl)
  | u, v, a :: p, hp, _, hpos => by
      classical
      rcases hp with ⟨hau, hpTail⟩
      by_cases hpnil : p = []
      · subst hpnil
        refine ⟨a, by simp, ?_, hpos a (by simp)⟩
        simpa [IsDirectedWalkFromTo] using hpTail
      · have hposTail : ∀ b ∈ (@List.toFinset A (Classical.decEq A) p), 0 < y b := by
          intro b hb
          exact hpos b (by simpa using List.mem_cons_of_mem a (List.mem_toFinset.mp hb))
        rcases exists_positive_incoming_arc_at_walkEndpoint
            (tail := tail) (head := head) (y := y) (u := head a) (v := v) (p := p)
            hpTail hpnil hposTail with ⟨b, hb, hbhead, hbpos⟩
        refine ⟨b, ?_, hbhead, hbpos⟩
        exact List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp hb))

/-- If a positive walk revisits an earlier vertex after one more positive arc, the repeated-vertex
suffix is already a positive closed walk with nodup internal vertices. -/
private theorem positiveWalkRepeatedVertex_yieldsCircuitSuffix
    {tail head : A → V} {y : A → ℝ}
    {s u : V} {p : List A} {a : A}
    (hp : IsDirectedWalkFromTo tail head s u p)
    (hnodup : (walkVerticesFrom head s p).Nodup)
    (hposp : ∀ b ∈ (@List.toFinset A (Classical.decEq A) p), 0 < y b)
    (htail : tail a = u)
    (hposa : 0 < y a)
    (hhead : head a ∈ walkVerticesFrom head s p) :
    ∃ c : List A, c ≠ [] ∧ IsDirectedWalkFromTo tail head (head a) (head a) c ∧
      (walkVerticesFrom head (head a) c).tail.Nodup ∧
      ∀ b ∈ (@List.toFinset A (Classical.decEq A) c), 0 < y b := by
  classical
  rcases directedWalk_split_at_visited_vertex hp hhead with
    ⟨p₁, p₂, rfl, hp₁, hp₂⟩
  let w := head a
  let c : List A := p₂ ++ [a]
  have hsingle : IsDirectedWalkFromTo tail head u w [a] := by
    exact ⟨htail, rfl⟩
  have hwalkc : IsDirectedWalkFromTo tail head w w c := by
    simpa [c, w] using directedWalk_append hp₂ hsingle
  have hsplitVertices :
      walkVerticesFrom head s (p₁ ++ p₂) =
        walkVerticesFrom head s p₁ ++ (walkVerticesFrom head w p₂).tail := by
    simpa [w] using walkVerticesFrom_append hp₁ hp₂
  have htailNodup : (walkVerticesFrom head w p₂).tail.Nodup := by
    have happendNodup :
        (walkVerticesFrom head s p₁ ++ (walkVerticesFrom head w p₂).tail).Nodup := by
      simpa [hsplitVertices] using hnodup
    exact List.Nodup.of_append_right happendNodup
  have hw_mem_prefix : w ∈ walkVerticesFrom head s p₁ :=
    terminalVertex_mem_walkVerticesFrom hp₁
  have hw_not_mem_suffixTail : w ∉ (walkVerticesFrom head w p₂).tail := by
    have happendNodup :
        (walkVerticesFrom head s p₁ ++ (walkVerticesFrom head w p₂).tail).Nodup := by
      simpa [hsplitVertices] using hnodup
    have hdisj :
        List.Disjoint (walkVerticesFrom head s p₁) ((walkVerticesFrom head w p₂).tail) :=
      List.disjoint_of_nodup_append happendNodup
    exact fun hwTail ↦ (List.disjoint_left.1 hdisj hw_mem_prefix hwTail)
  have hcTailNodup : (walkVerticesFrom head w c).tail.Nodup := by
    have hvertices_c :
        walkVerticesFrom head w c = walkVerticesFrom head w p₂ ++ [w] := by
      have happ := walkVerticesFrom_append hp₂ hsingle
      simpa [c, w, walkVerticesFrom, htail] using happ
    have htail_append :
        (walkVerticesFrom head w c).tail = (walkVerticesFrom head w p₂).tail ++ [w] := by
      cases p₂ with
      | nil =>
          simp [walkVerticesFrom, c, w]
      | cons b p₂ =>
          simp [hvertices_c, walkVerticesFrom]
    have hdisjTail : List.Disjoint (walkVerticesFrom head w p₂).tail [w] := by
      refine List.disjoint_left.2 ?_
      intro x hx hxw
      have hxw' : x = w := by simpa using hxw
      subst hxw'
      exact hw_not_mem_suffixTail hx
    have hnodupTailAppend :
        ((walkVerticesFrom head w p₂).tail ++ [w]).Nodup :=
      List.Nodup.append htailNodup (by simp) hdisjTail
    simpa [htail_append] using hnodupTailAppend
  refine ⟨c, by simp [c], hwalkc, hcTailNodup, ?_⟩
  intro b hb
  have hbList : b ∈ c := List.mem_toFinset.mp hb
  change b ∈ p₂ ++ [a] at hbList
  rcases List.mem_append.mp hbList with hb₂ | hbA
  · exact hposp b (by simpa using List.mem_append.mpr (Or.inr hb₂))
  · have hbEq : b = a := by simpa using hbA
    subst hbEq
    exact hposa

/-- Enlarging the supporting arc set only enlarges the induced undirected support graph. -/
private theorem supportGraph_mono
    {tail head : A → V} {C D : Finset A} (hCD : C ⊆ D) :
    (arcInducedDigraph tail head C).toSimpleGraphInclusive ≤
      (arcInducedDigraph tail head D).toSimpleGraphInclusive := by
  intro u v huv
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv ⊢
  rcases huv with ⟨hne, huv | huv⟩
  · refine ⟨hne, Or.inl ?_⟩
    rcases (arcInducedDigraph_adj_iff tail head C u v).1 huv with ⟨a, haC, htail, hhead⟩
    exact (arcInducedDigraph_adj_iff tail head D u v).2 ⟨a, hCD haC, htail, hhead⟩
  · refine ⟨hne, Or.inr ?_⟩
    rcases (arcInducedDigraph_adj_iff tail head C v u).1 huv with ⟨a, haC, htail, hhead⟩
    exact (arcInducedDigraph_adj_iff tail head D v u).2 ⟨a, hCD haC, htail, hhead⟩

/-- The terminal vertex of a directed walk is the last visited vertex. -/
private theorem getLast_walkVerticesFrom
    {tail head : A → V} :
    ∀ {u v : V} {p : List A}, IsDirectedWalkFromTo tail head u v p →
      let hne : walkVerticesFrom head u p ≠ [] := by
        cases p <;> simp [walkVerticesFrom]
      (walkVerticesFrom head u p).getLast hne = v
  | u, v, [], hwalk => by
      simpa [walkVerticesFrom, IsDirectedWalkFromTo] using hwalk
  | u, v, a :: p, hwalk => by
      rcases hwalk with ⟨_, hp⟩
      cases p with
      | nil =>
          simpa [walkVerticesFrom] using getLast_walkVerticesFrom hp
      | cons b p =>
          simpa [walkVerticesFrom] using getLast_walkVerticesFrom hp

/-- The tail sequence of a directed walk is the visited-vertex list with the terminal vertex
removed. -/
private theorem directedWalk_map_tail_eq_dropLast_walkVertices
    {tail head : A → V} :
    ∀ {u v : V} {p : List A}, IsDirectedWalkFromTo tail head u v p →
      p.map tail = (walkVerticesFrom head u p).dropLast
  | _, _, [], _ => by
      simp [walkVerticesFrom]
  | u, v, a :: p, hwalk => by
      rcases hwalk with ⟨hau, hp⟩
      cases p with
      | nil =>
          simp [walkVerticesFrom, hau]
      | cons b p =>
          simp [walkVerticesFrom, hau, directedWalk_map_tail_eq_dropLast_walkVertices hp]

/-- Every directed walk yields an undirected support walk in the induced support graph with
the same visited-vertex set. -/
private theorem exists_supportWalk_of_directedWalk
    {tail head : A → V} :
    ∀ {u v : V} {p : List A}, IsDirectedWalkFromTo tail head u v p →
      ∃ q : ((arcInducedDigraph tail head (@List.toFinset A (Classical.decEq A) p)).toSimpleGraphInclusive).Walk u v,
        ∀ x, x ∈ q.support ↔ x ∈ walkVerticesFrom head u p
  | u, v, [], hwalk => by
      have huv : u = v := by
        simpa [IsDirectedWalkFromTo] using hwalk
      subst v
      refine ⟨SimpleGraph.Walk.nil, ?_⟩
      intro x
      simp [walkVerticesFrom]
  | u, v, a :: p, hwalk => by
      classical
      rcases hwalk with ⟨hau, hp⟩
      rcases exists_supportWalk_of_directedWalk hp with ⟨q, hq⟩
      have hsubset : (@List.toFinset A (Classical.decEq A) p) ⊆ (@List.toFinset A (Classical.decEq A) (a :: p)) := by
        intro b hb
        exact List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp hb))
      let q' :
          ((arcInducedDigraph tail head (@List.toFinset A (Classical.decEq A) (a :: p))).toSimpleGraphInclusive).Walk
            (head a) v :=
        q.mapLe (supportGraph_mono (tail := tail) (head := head) hsubset)
      have hq' : ∀ x, x ∈ q'.support ↔ x ∈ walkVerticesFrom head (head a) p := by
        intro x
        have hsupport : q'.support = q.support := by
          simpa [q'] using
            (SimpleGraph.Walk.support_mapLe_eq_support
              (p := q)
              (h := supportGraph_mono (tail := tail) (head := head) hsubset))
        rw [hsupport]
        exact hq x
      by_cases hloop : u = head a
      · subst hloop
        refine ⟨q', ?_⟩
        intro x
        have hstart_mem : head a ∈ walkVerticesFrom head (head a) p := by
          cases p with
          | nil =>
              simp [walkVerticesFrom]
          | cons b p =>
              simp [walkVerticesFrom]
        constructor
        · intro hx
          have hx' := (hq' x).1 hx
          exact List.mem_cons_of_mem _ hx'
        · intro hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact (hq' _).2 hstart_mem
          · exact (hq' _).2 hx'
      · have hadj :
          ((arcInducedDigraph tail head (@List.toFinset A (Classical.decEq A) (a :: p))).toSimpleGraphInclusive).Adj u
            (head a) := by
          rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
          refine ⟨hloop, Or.inl ?_⟩
          exact (arcInducedDigraph_adj_iff tail head (@List.toFinset A (Classical.decEq A) (a :: p)) u (head a)).2
            ⟨a, by simp, hau, rfl⟩
        refine ⟨SimpleGraph.Walk.cons hadj q', ?_⟩
        intro x
        constructor
        · intro hx
          rw [SimpleGraph.Walk.support_cons] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simp [walkVerticesFrom]
          · exact List.mem_cons_of_mem _ ((hq' x).1 hx)
        · intro hx
          rw [SimpleGraph.Walk.support_cons]
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · exact List.mem_cons_of_mem _ ((hq' x).2 hx)

/-- Every visited vertex of a nonempty closed walk is incident to its support arc set. -/
private theorem mem_circuitVertexSet_of_mem_walkVertices_closedWalk
    {tail head : A → V} {w : V} {c : List A}
    (hc_ne : c ≠ []) (hc_walk : IsDirectedWalkFromTo tail head w w c) {v : V}
    (hv : v ∈ walkVerticesFrom head w c) :
    v ∈ circuitVertexSet tail head (@List.toFinset A (Classical.decEq A) c) := by
  classical
  apply (mem_circuitVertexSet_iff _ _ _ _).2
  cases c with
  | nil =>
      exact False.elim (hc_ne rfl)
  | cons a c =>
      rcases hc_walk with ⟨hau, _⟩
      rw [walkVerticesFrom_eq_start_cons_map_head] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨a, by simp, Or.inl hau⟩
      · rcases List.mem_map.mp hv with ⟨b, hb, rfl⟩
        exact ⟨b, List.mem_toFinset.mpr hb, Or.inr rfl⟩

/-- Every incident vertex of the support arc set appears on the closed walk. -/
private theorem mem_walkVertices_of_mem_circuitVertexSet
    {tail head : A → V} {w : V} {c : List A}
    (hc_walk : IsDirectedWalkFromTo tail head w w c) {v : V}
    (hv : v ∈ circuitVertexSet tail head (@List.toFinset A (Classical.decEq A) c)) :
    v ∈ walkVerticesFrom head w c := by
  classical
  rcases (mem_circuitVertexSet_iff _ _ _ _).1 hv with ⟨a, haC, htail | hhead⟩
  · simpa [htail] using
      tail_mem_walkVerticesFrom_of_mem hc_walk (List.mem_toFinset.mp haC)
  · exact List.mem_of_mem_tail <|
      by simpa [hhead] using
        head_mem_walkVerticesTail_of_mem (head := head) (u := w) (p := c)
          (List.mem_toFinset.mp haC)

/-- The support graph of a nonempty closed directed walk is connected on its incident vertices. -/
private theorem connectedSupport_of_closedWalk
    {tail head : A → V} {w : V} {c : List A}
    (hc_ne : c ≠ []) (hc_walk : IsDirectedWalkFromTo tail head w w c) :
    ((arcInducedDigraph tail head (@List.toFinset A (Classical.decEq A) c)).toSimpleGraphInclusive.induce
      (circuitVertexSet tail head (@List.toFinset A (Classical.decEq A) c))).Connected := by
  classical
  let G := (arcInducedDigraph tail head (@List.toFinset A (Classical.decEq A) c)).toSimpleGraphInclusive
  rcases exists_supportWalk_of_directedWalk hc_walk with ⟨q, hq⟩
  have hconn : (G.induce {v | v ∈ q.support}).Connected := q.connected_induce_support
  have hverts : {v | v ∈ q.support} = circuitVertexSet tail head (@List.toFinset A (Classical.decEq A) c) := by
    ext v
    constructor
    · intro hv
      exact mem_circuitVertexSet_of_mem_walkVertices_closedWalk hc_ne hc_walk ((hq v).1 hv)
    · intro hv
      exact (hq v).2 (mem_walkVertices_of_mem_circuitVertexSet hc_walk hv)
  rw [hverts] at hconn
  simpa [G] using hconn

/-- In a nonempty closed walk, the tail-vertex list and head-vertex list have the same underlying
membership. -/
private theorem mem_map_tail_iff_mem_map_head_of_closedWalk
    {tail head : A → V} {w : V} {c : List A}
    (hc_ne : c ≠ []) (hc_walk : IsDirectedWalkFromTo tail head w w c) {v : V} :
    v ∈ c.map tail ↔ v ∈ c.map head := by
  let L := walkVerticesFrom head w c
  have hL_ne : L ≠ [] := by
    cases c with
    | nil =>
        exact False.elim (hc_ne rfl)
    | cons a c =>
        simp [L, walkVerticesFrom]
  have hL_head : L.head hL_ne = L.getLast hL_ne := by
    have hhead : L.head hL_ne = w := by
      cases c with
      | nil =>
          exact False.elim (hc_ne rfl)
      | cons a c =>
          simp [L, walkVerticesFrom]
    have hlast : L.getLast hL_ne = w := by
      simpa [L] using getLast_walkVerticesFrom hc_walk
    exact hhead.trans hlast.symm
  have hrot : L.dropLast ~r L.tail := List.IsRotated.dropLast_tail hL_ne hL_head
  simpa
    [L, directedWalk_map_tail_eq_dropLast_walkVertices hc_walk, walkVerticesFrom_tail_eq_map_head]
    using (hrot.mem_iff (a := v))

/-- The tail-vertex list of a nonempty closed walk is nodup whenever the head-vertex list is
nodup. -/
private theorem map_tail_nodup_of_closedWalk_tailNodup
    {tail head : A → V} {w : V} {c : List A}
    (hc_ne : c ≠ []) (hc_walk : IsDirectedWalkFromTo tail head w w c)
    (hc_nodup : (walkVerticesFrom head w c).tail.Nodup) :
    (c.map tail).Nodup := by
  let L := walkVerticesFrom head w c
  have hL_ne : L ≠ [] := by
    cases c with
    | nil =>
        exact False.elim (hc_ne rfl)
    | cons a c =>
        simp [L, walkVerticesFrom]
  have hL_head : L.head hL_ne = L.getLast hL_ne := by
    have hhead : L.head hL_ne = w := by
      cases c with
      | nil =>
          exact False.elim (hc_ne rfl)
      | cons a c =>
          simp [L, walkVerticesFrom]
    have hlast : L.getLast hL_ne = w := by
      simpa [L] using getLast_walkVerticesFrom hc_walk
    exact hhead.trans hlast.symm
  have hrot : L.dropLast ~r L.tail := List.IsRotated.dropLast_tail hL_ne hL_head
  have hdrop : L.dropLast.Nodup := (hrot.nodup_iff).2 hc_nodup
  simpa
    [L, directedWalk_map_tail_eq_dropLast_walkVertices hc_walk, walkVerticesFrom_tail_eq_map_head]
    using hdrop

/-- Each incident vertex of a nonempty closed walk is the head of exactly one support arc when the
internal visited vertices are pairwise distinct. -/
private theorem incomingArcCount_one_of_closedWalk_tailNodup
    {tail head : A → V} {w : V} {c : List A}
    (hc_ne : c ≠ []) (hc_walk : IsDirectedWalkFromTo tail head w w c)
    (hc_nodup : (walkVerticesFrom head w c).tail.Nodup) :
    ∀ v ∈ circuitVertexSet tail head (@List.toFinset A (Classical.decEq A) c),
      incomingArcCount head (@List.toFinset A (Classical.decEq A) c) v = 1 := by
  classical
  intro v hv
  have hheadNodup : (c.map head).Nodup := by
    simpa [walkVerticesFrom_tail_eq_map_head] using hc_nodup
  have hheadInj := List.inj_on_of_nodup_map hheadNodup
  have hexists : ∃ a, a ∈ (@List.toFinset A (Classical.decEq A) c) ∧ head a = v := by
    rcases (mem_circuitVertexSet_iff _ _ _ _).1 hv with ⟨a, haC, htail | hhead⟩
    · have htail_mem : v ∈ c.map tail := by
        rw [← htail]
        exact List.mem_map.mpr ⟨a, List.mem_toFinset.mp haC, rfl⟩
      have hhead_mem : v ∈ c.map head :=
        (mem_map_tail_iff_mem_map_head_of_closedWalk hc_ne hc_walk).1 htail_mem
      rcases List.mem_map.mp hhead_mem with ⟨b, hb, rfl⟩
      exact ⟨b, List.mem_toFinset.mpr hb, rfl⟩
    · exact ⟨a, haC, hhead⟩
  rcases hexists with ⟨a, haC, hheada⟩
  rw [incomingArcCount_eq_card_filter, Finset.card_eq_one]
  refine ⟨a, ?_⟩
  ext b
  constructor
  · intro hb
    have hbC : b ∈ (@List.toFinset A (Classical.decEq A) c) := (Finset.mem_filter.mp hb).1
    have hbhead : head b = v := (Finset.mem_filter.mp hb).2
    have hEq : b = a :=
      hheadInj (List.mem_toFinset.mp hbC) (List.mem_toFinset.mp haC) (hbhead.trans hheada.symm)
    simp [hEq]
  · intro hb
    have hEq : b = a := by simpa using hb
    subst hEq
    simp [haC, hheada]

/-- Each incident vertex of a nonempty closed walk is the tail of exactly one support arc when the
internal visited vertices are pairwise distinct. -/
private theorem outgoingArcCount_one_of_closedWalk_tailNodup
    {tail head : A → V} {w : V} {c : List A}
    (hc_ne : c ≠ []) (hc_walk : IsDirectedWalkFromTo tail head w w c)
    (hc_nodup : (walkVerticesFrom head w c).tail.Nodup) :
    ∀ v ∈ circuitVertexSet tail head (@List.toFinset A (Classical.decEq A) c),
      outgoingArcCount tail (@List.toFinset A (Classical.decEq A) c) v = 1 := by
  classical
  intro v hv
  have htailNodup : (c.map tail).Nodup :=
    map_tail_nodup_of_closedWalk_tailNodup hc_ne hc_walk hc_nodup
  have htailInj := List.inj_on_of_nodup_map htailNodup
  have hexists : ∃ a, a ∈ (@List.toFinset A (Classical.decEq A) c) ∧ tail a = v := by
    rcases (mem_circuitVertexSet_iff _ _ _ _).1 hv with ⟨a, haC, htail | hhead⟩
    · exact ⟨a, haC, htail⟩
    · have hhead_mem : v ∈ c.map head := by
        rw [← hhead]
        exact List.mem_map.mpr ⟨a, List.mem_toFinset.mp haC, rfl⟩
      have htail_mem : v ∈ c.map tail :=
        (mem_map_tail_iff_mem_map_head_of_closedWalk hc_ne hc_walk).2 hhead_mem
      rcases List.mem_map.mp htail_mem with ⟨b, hb, rfl⟩
      exact ⟨b, List.mem_toFinset.mpr hb, rfl⟩
  rcases hexists with ⟨a, haC, htaila⟩
  rw [outgoingArcCount_eq_card_filter, Finset.card_eq_one]
  refine ⟨a, ?_⟩
  ext b
  constructor
  · intro hb
    have hbC : b ∈ (@List.toFinset A (Classical.decEq A) c) := (Finset.mem_filter.mp hb).1
    have hbtail : tail b = v := (Finset.mem_filter.mp hb).2
    have hEq : b = a :=
      htailInj (List.mem_toFinset.mp hbC) (List.mem_toFinset.mp haC) (hbtail.trans htaila.symm)
    simp [hEq]
  · intro hb
    have hEq : b = a := by simpa using hb
    subst hEq
    simp [haC, htaila]

/-- A nonempty closed walk with nodup internal visited vertices already has simple-circuit
support. -/
private theorem isSimpleCircuit_of_closedWalk_tailNodup
    {tail head : A → V} {w : V} {c : List A}
    (hc_ne : c ≠ []) (hc_walk : IsDirectedWalkFromTo tail head w w c)
    (hc_nodup : (walkVerticesFrom head w c).tail.Nodup) :
    IsSimpleCircuit tail head (@List.toFinset A (Classical.decEq A) c) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · cases c with
    | nil =>
        exact False.elim (hc_ne rfl)
    | cons a c =>
        exact ⟨a, by simp⟩
  · exact connectedSupport_of_closedWalk hc_ne hc_walk
  · intro v hv
    exact ⟨incomingArcCount_one_of_closedWalk_tailNodup hc_ne hc_walk hc_nodup v hv,
      outgoingArcCount_one_of_closedWalk_tailNodup hc_ne hc_walk hc_nodup v hv⟩

/-- In a circulation, any vertex with a positive incoming arc also has a positive outgoing arc. -/
private theorem exists_positive_outgoing_arc_of_positive_incoming_circulation
    [Fintype A] {tail head : A → V} {z : A → ℝ}
    (hz : IsCirculation tail head z) {v : V}
    (hin : ∃ a, head a = v ∧ 0 < z a) :
    ∃ a, tail a = v ∧ 0 < z a := by
  have hin_pos : 0 < incoming head z v := by
    rcases hin with ⟨a, ha, hza⟩
    rw [incoming_def]
    have ha_mem : a ∈ incomingArcs head v := by
      simp [ha]
    have hle :
        z a ≤ Finset.sum (incomingArcs head v) z := by
      exact Finset.single_le_sum (fun b hb ↦ hz.nonneg b) ha_mem
    exact lt_of_lt_of_le hza hle
  have hout_pos : 0 < outgoing tail z v := by
    rw [← hz.flow_conservation v]
    exact hin_pos
  rw [outgoing_def] at hout_pos
  rcases (Finset.sum_pos_iff_of_nonneg (fun a _ ↦ hz.nonneg a)).mp hout_pos with
    ⟨a, ha, hza⟩
  exact ⟨a, mem_outgoingArcs_iff.mp ha, hza⟩

/-- A circulation with a positive arc contains a positive closed walk whose internal visited
vertices are pairwise distinct. -/
private theorem positiveSupportClosedWalk_of_circulation
    [Fintype A] {tail head : A → V} {z : A → ℝ}
    (hz : IsCirculation tail head z)
    (hpos : ∃ a, 0 < z a) :
    ∃ w : V, ∃ c : List A, c ≠ [] ∧ IsDirectedWalkFromTo tail head w w c ∧
      (walkVerticesFrom head w c).tail.Nodup ∧
      ∀ a ∈ (@List.toFinset A (Classical.decEq A) c), 0 < z a := by
  classical
  rcases hpos with ⟨a₀, hza₀⟩
  let s := tail a₀
  by_cases hloop : head a₀ = s
  · refine ⟨s, [a₀], by simp, ?_, ?_, ?_⟩
    · simp [IsDirectedWalkFromTo, s, hloop]
    · simp [walkVerticesFrom, hloop]
    · intro a ha
      have ha' : a = a₀ := by simpa using ha
      simpa [ha'] using hza₀
  · let S : Set (List A) :=
      {p | ∃ u, IsDirectedWalkFromTo tail head s u p ∧
          (walkVerticesFrom head s p).Nodup ∧
          ∀ b ∈ (@List.toFinset A (Classical.decEq A) p), 0 < z b}
    have hSfinite : S.Finite := by
      refine (List.finite_length_le A (Fintype.card A)).subset ?_
      intro p hpS
      rcases hpS with ⟨u, hwalk, hnodup, _⟩
      have hpNodup : p.Nodup := directedWalk_nodup_of_verticesNodup hwalk hnodup
      exact List.Nodup.length_le_card hpNodup
    have ha₀_in_S : [a₀] ∈ S := by
      refine ⟨head a₀, ?_, ?_, ?_⟩
      · simp [IsDirectedWalkFromTo, s]
      · simpa [walkVerticesFrom, List.mem_singleton, eq_comm, s] using
          (List.nodup_cons.2
            ⟨by simpa [s, List.mem_singleton, eq_comm] using hloop, List.nodup_singleton _⟩)
      · intro b hb
        have hb' : b = a₀ := by simpa using hb
        simpa [hb'] using hza₀
    have hSnonempty : S.Nonempty := ⟨[a₀], ha₀_in_S⟩
    rcases Set.exists_max_image S List.length hSfinite hSnonempty with ⟨p, hpS, hpmax⟩
    rcases hpS with ⟨u, hwalk, hnodup, hposp⟩
    have hp_nonempty : p ≠ [] := by
      have hmax₀ := hpmax [a₀] ha₀_in_S
      intro hpnil
      simp [hpnil] at hmax₀
    have hin :
        ∃ a, a ∈ (@List.toFinset A (Classical.decEq A) p) ∧ head a = u ∧ 0 < z a :=
      exists_positive_incoming_arc_at_walkEndpoint hwalk hp_nonempty hposp
    rcases exists_positive_outgoing_arc_of_positive_incoming_circulation hz
        (by
          rcases hin with ⟨a, _, ha, hza⟩
          exact ⟨a, ha, hza⟩) with ⟨a, htail, hza⟩
    by_cases hvisited : head a ∈ walkVerticesFrom head s p
    · rcases positiveWalkRepeatedVertex_yieldsCircuitSuffix hwalk hnodup hposp htail hza hvisited
          with ⟨c, hc_ne, hwalkc, hnodupc, hcpos⟩
      exact ⟨head a, c, hc_ne, hwalkc, hnodupc, hcpos⟩
    · have hsingle : IsDirectedWalkFromTo tail head u (head a) [a] := by
        exact ⟨htail, rfl⟩
      have hwalk' : IsDirectedWalkFromTo tail head s (head a) (p ++ [a]) := by
        exact directedWalk_append hwalk hsingle
      have hvertices' :
          walkVerticesFrom head s (p ++ [a]) = walkVerticesFrom head s p ++ [head a] := by
        have happ := walkVerticesFrom_append hwalk hsingle
        simpa [walkVerticesFrom] using happ
      have hnodup' : (walkVerticesFrom head s (p ++ [a])).Nodup := by
        rw [hvertices']
        refine List.Nodup.append hnodup (by simp) ?_
        refine List.disjoint_left.2 ?_
        intro x hx hxlast
        have hxhead : x = head a := by simpa using hxlast
        subst hxhead
        exact hvisited hx
      have hpos' : ∀ b ∈ (@List.toFinset A (Classical.decEq A) (p ++ [a])), 0 < z b := by
        intro b hb
        have hb' : b ∈ p ++ [a] := List.mem_toFinset.mp hb
        rcases List.mem_append.mp hb' with hb | hb
        · exact hposp b (by simpa using hb)
        · have hbEq : b = a := by simpa using hb
          subst hbEq
          exact hza
      have hpS' : p ++ [a] ∈ S := by
        exact ⟨head a, hwalk', hnodup', hpos'⟩
      have hle := hpmax (p ++ [a]) hpS'
      have : False := by
        simp at hle
      exact False.elim this

/-- Every nonzero circulation contains a simple circuit inside its positive support. -/
private theorem exists_simpleCircuit_subset_positiveSupport
    [Fintype A] {tail head : A → V} {x : A → ℝ}
    (hx : x ∈ circulationCone tail head) (hx_ne : x ≠ 0) :
    ∃ C : Finset A, IsSimpleCircuit tail head C ∧ ∀ a ∈ C, 0 < x a := by
  classical
  rw [mem_circulationCone_iff, isCirculation_iff] at hx
  rcases hx with ⟨hflow, hnonneg⟩
  have hpos : ∃ a, 0 < x a := by
    by_contra hno
    apply hx_ne
    ext a
    have hxa_nonneg : 0 ≤ x a := hnonneg a
    have hxa_nonpos : x a ≤ 0 := by
      by_contra hxa_pos
      exact hno ⟨a, lt_of_not_ge hxa_pos⟩
    exact le_antisymm hxa_nonpos hxa_nonneg
  rcases positiveSupportClosedWalk_of_circulation ⟨hflow, hnonneg⟩ hpos with
    ⟨w, c, hc_ne, hc_walk, hc_nodup, hc_pos⟩
  let C : Finset A := (@List.toFinset A (Classical.decEq A) c)
  have hC_simple : IsSimpleCircuit tail head C := by
    simpa [C] using isSimpleCircuit_of_closedWalk_tailNodup hc_ne hc_walk hc_nodup
  refine ⟨C, hC_simple, ?_⟩
  intro a haC
  exact hc_pos a haC

end

/-- Every nonzero circulation contains a simple circuit inside its positive support. -/
public theorem existsSimpleCircuitSubsetPositiveSupport
    {V A : Type*} [Fintype A] {tail head : A → V} {x : A → ℝ}
    (hx : x ∈ circulationCone tail head) (hx_ne : x ≠ 0) :
    ∃ C : Finset A, IsSimpleCircuit tail head C ∧ ∀ a ∈ C, 0 < x a := by
  classical
  exact exists_simpleCircuit_subset_positiveSupport hx hx_ne

/-- Summing incoming flow over all vertices counts each arc exactly once. -/
public theorem sum_incoming_eq_total
    {V A : Type*} [Fintype V] [Fintype A]
    (head : A → V) (x : A → ℝ) :
    (∑ v : V, incoming head x v) = ∑ a : A, x a := by
  classical
  -- Each arc contributes to the incoming sum exactly at its head.
  change (∑ v : V, (Finset.univ.filter fun a ↦ head a = v).sum x) = ∑ a : A, x a
  calc
    (∑ v : V, (Finset.univ.filter fun a ↦ head a = v).sum x)
        = ∑ a : A, ∑ v : V, if head a = v then x a else 0 := by
            simp [Finset.sum_comm, Finset.sum_filter]
    _ = ∑ a : A, x a := by
          refine Finset.sum_congr rfl ?_
          intro a ha
          simp

/-- Summing outgoing flow over all vertices counts each arc exactly once. -/
public theorem sum_outgoing_eq_total
    {V A : Type*} [Fintype V] [Fintype A]
    (tail : A → V) (x : A → ℝ) :
    (∑ v : V, outgoing tail x v) = ∑ a : A, x a := by
  classical
  -- Each arc contributes to the outgoing sum exactly at its tail.
  change (∑ v : V, (Finset.univ.filter fun a ↦ tail a = v).sum x) = ∑ a : A, x a
  calc
    (∑ v : V, (Finset.univ.filter fun a ↦ tail a = v).sum x)
        = ∑ a : A, ∑ v : V, if tail a = v then x a else 0 := by
            simp [Finset.sum_comm, Finset.sum_filter]
    _ = ∑ a : A, x a := by
          refine Finset.sum_congr rfl ?_
          intro a ha
          simp

/-- Conservation at every nonroot vertex forces conservation at `root`. -/
public theorem balance_at_root_of_balance_off_root
    {A : Type*} [Fintype A]
    {n : ℕ} (root : Fin n) (tail head : A → Fin n) (u : A → ℝ)
    (hbal : ∀ v : {v : Fin n // v ≠ root}, incoming head u v.1 = outgoing tail u v.1) :
    incoming head u root = outgoing tail u root := by
  classical
  have hin_total : (∑ v : Fin n, incoming head u v) = ∑ a : A, u a :=
    sum_incoming_eq_total head u
  have hout_total : (∑ v : Fin n, outgoing tail u v) = ∑ a : A, u a :=
    sum_outgoing_eq_total tail u
  have hin_split :=
    Fintype.sum_subtype_add_sum_subtype (p := fun v : Fin n ↦ v = root)
      (fun v : Fin n ↦ incoming head u v)
  have hout_split :=
    Fintype.sum_subtype_add_sum_subtype (p := fun v : Fin n ↦ v = root)
      (fun v : Fin n ↦ outgoing tail u v)
  have hroot (v : {v : Fin n // v = root}) : (v : Fin n) = root := v.property
  rw [hin_total] at hin_split
  rw [hout_total] at hout_split
  have hin_split' :
      incoming head u root +
        ∑ v : {v : Fin n // v ≠ root}, incoming head u v.1 = ∑ a : A, u a := by
    simpa [hroot] using hin_split
  have hout_split' :
      outgoing tail u root +
        ∑ v : {v : Fin n // v ≠ root}, outgoing tail u v.1 = ∑ a : A, u a := by
    simpa [hroot] using hout_split
  have hnonroot :
      ∑ v : {v : Fin n // v ≠ root}, incoming head u v.1 =
        ∑ v : {v : Fin n // v ≠ root}, outgoing tail u v.1 := by
    refine Finset.sum_congr rfl ?_
    intro v hv
    exact hbal v
  calc
    incoming head u root = ∑ a : A, u a -
        ∑ v : {v : Fin n // v ≠ root}, incoming head u v.1 := by
          linarith [hin_split']
    _ = ∑ a : A, u a -
        ∑ v : {v : Fin n // v ≠ root}, outgoing tail u v.1 := by
          rw [hnonroot]
    _ = outgoing tail u root := by
          linarith [hout_split']

/-- A simple circuit has as many arcs as incident vertices. -/
public theorem IsSimpleCircuit.card_eq_cardVertices
    {V A : Type*} {tail head : A → V} {C : Finset A}
    (hC : IsSimpleCircuit tail head C) :
    C.card = (circuitVertices tail head C).card := by
  classical
  have hsubset :
      circuitVertices tail head C ⊆ C.image head := by
    intro v hv
    have hv' : v ∈ circuitVertexSet tail head C :=
      (mem_circuitVertices_iff tail head C v).1 hv
    rcases NetworkFlow.IsSimpleCircuit.existsUnique_incomingArc hC v hv' with ⟨a, ha, _⟩
    exact Finset.mem_image.mpr ⟨a, ha.1, ha.2⟩
  have hsuperset :
      C.image head ⊆ circuitVertices tail head C := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
    exact (mem_circuitVertices_iff tail head C (head a)).2
      ((mem_circuitVertexSet_iff tail head C (head a)).2 ⟨a, ha, Or.inr rfl⟩)
  have hEq : circuitVertices tail head C = C.image head :=
    Finset.Subset.antisymm hsubset hsuperset
  have hinj : Set.InjOn head (↑C : Set A) := by
    intro a ha b hb hab
    have hva : head a ∈ circuitVertexSet tail head C := by
      exact (mem_circuitVertexSet_iff tail head C (head a)).2 ⟨a, ha, Or.inr rfl⟩
    rcases NetworkFlow.IsSimpleCircuit.existsUnique_incomingArc hC (head a) hva with ⟨c, hc, huniq⟩
    have ha' : a ∈ C ∧ head a = head a := ⟨ha, rfl⟩
    have hb' : b ∈ C ∧ head b = head a := ⟨hb, hab.symm⟩
    calc
      a = c := huniq a ha'
      _ = b := (huniq b hb').symm
  rw [hEq]
  exact (Finset.card_image_iff.mpr hinj).symm

/-- Pairing a circuit characteristic vector with any weight vector
reduces to summing those weights over the circuit arcs. -/
public theorem circuitCharacteristicVector_dot_eq_sum
    {A : Type*} [Fintype A]
    (C : Finset A) (d : A → ℝ) :
    circuitCharacteristicVector C ⬝ᵥ d = Finset.sum C d := by
  classical
  -- The characteristic vector is `1` on `C` and `0` off `C`, so only circuit arcs survive.
  simp [dotProduct, circuitCharacteristicVector_apply]

/-- Every nonzero circulation is the sum of a positive multiple of a simple circuit vector
and a circulation with strictly smaller positive support. -/
public theorem exists_circuit_subtraction_of_ne_zero
    {V A : Type*} [Fintype A] {tail head : A → V} {x : A → ℝ}
    (hx : x ∈ circulationCone tail head) (hx_ne : x ≠ 0) :
    ∃ C : Finset A, ∃ μ : ℝ, ∃ y : A → ℝ,
      IsSimpleCircuit tail head C ∧
        0 < μ ∧
        y ∈ circulationCone tail head ∧
        x = y + μ • circuitCharacteristicVector C ∧
        (Finset.univ.filter (fun a ↦ 0 < y a)).card <
          (Finset.univ.filter (fun a ↦ 0 < x a)).card := by
  classical
  rcases NetworkFlow.existsSimpleCircuitSubsetPositiveSupport hx hx_ne with ⟨C, hC, hposC⟩
  let values : Finset ℝ := C.image x
  have hvalues_nonempty : values.Nonempty := by
    rcases hC.nonempty with ⟨a, ha⟩
    exact ⟨x a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
  let μ : ℝ := values.min' hvalues_nonempty
  have hμ_pos : 0 < μ := by
    rcases Finset.mem_image.mp (Finset.min'_mem values hvalues_nonempty) with ⟨a, haC, hμ_eq⟩
    have hμ_eq' : μ = x a := by
      simpa [μ] using hμ_eq.symm
    rw [hμ_eq']
    exact hposC a haC
  have hμ_le : ∀ a, a ∈ C → μ ≤ x a := by
    intro a haC
    exact Finset.min'_le values (x a) (Finset.mem_image.mpr ⟨a, haC, rfl⟩)
  let z : A → ℝ := μ • circuitCharacteristicVector C
  let y : A → ℝ := x - z
  have hx_circ : IsCirculation tail head x := (mem_circulationCone_iff tail head x).1 hx
  have hz_mem : z ∈ circulationCone tail head := by
    -- The simple-circuit characteristic vector stays in the circulation cone under nonnegative
    -- scaling.
    exact NetworkFlow.smul_mem_circulationCone
      (NetworkFlow.circuitCharacteristicVector_mem_circulationCone hC) (le_of_lt hμ_pos)
  have hz_circ : IsCirculation tail head z := (mem_circulationCone_iff tail head z).1 hz_mem
  have hy_mem : y ∈ circulationCone tail head := by
    -- Subtracting the minimum circuit value preserves nonnegativity and the balance equations.
    rw [NetworkFlow.mem_circulationCone_iff, NetworkFlow.isCirculation_iff]
    refine ⟨?_, ?_⟩
    · intro v
      calc
        incoming head y v = incoming head x v - incoming head z v := by
          simp [y, NetworkFlow.incoming_def, Finset.sum_sub_distrib]
        _ = outgoing tail x v - outgoing tail z v := by
          simp only [hx_circ.flow_conservation v, hz_circ.flow_conservation v]
        _ = outgoing tail y v := by
          simp [y, NetworkFlow.outgoing_def, Finset.sum_sub_distrib]
    · intro a
      by_cases ha : a ∈ C
      · have hsub_nonneg : 0 ≤ x a - μ := sub_nonneg.mpr (hμ_le a ha)
        simpa [y, z, circuitCharacteristicVector_apply, ha, Pi.smul_apply] using hsub_nonneg
      · simpa [y, z, circuitCharacteristicVector_apply, ha, Pi.smul_apply] using hx_circ.nonneg a
  have hdecomp : x = y + μ • circuitCharacteristicVector C := by
    -- The remainder `y` was defined by subtracting exactly this circuit contribution.
    ext a
    by_cases ha : a ∈ C
    · simp [y, z, circuitCharacteristicVector_apply, ha, Pi.smul_apply]
    · simp [y, z, circuitCharacteristicVector_apply, ha, Pi.smul_apply]
  have hsubset :
      Finset.univ.filter (fun a ↦ 0 < y a) ⊆ Finset.univ.filter (fun a ↦ 0 < x a) := by
    intro a ha
    have hy_pos : 0 < y a := (Finset.mem_filter.mp ha).2
    have hz_nonneg : 0 ≤ z a := hz_circ.nonneg a
    have hx_eval : x a = y a + z a := by
      have hx_eval' := congrArg (fun f : A → ℝ ↦ f a) hdecomp
      simpa [z] using hx_eval'
    have hx_pos : 0 < x a := by
      linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hx_pos⟩
  rcases Finset.mem_image.mp (Finset.min'_mem values hvalues_nonempty) with ⟨a₀, ha₀C, hμ_eq⟩
  have ha₀_mem_x :
      a₀ ∈ Finset.univ.filter (fun a ↦ 0 < x a) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, hposC a₀ ha₀C⟩
  have ha₀_not_mem_y :
      a₀ ∉ Finset.univ.filter (fun a ↦ 0 < y a) := by
    intro ha₀_mem
    have hy_pos : 0 < y a₀ := (Finset.mem_filter.mp ha₀_mem).2
    have hx_eqμ : x a₀ = μ := by
      simpa [μ] using hμ_eq
    have hy_zero : y a₀ = 0 := by
      simp [y, z, circuitCharacteristicVector_apply, ha₀C, Pi.smul_apply, hx_eqμ]
    simp [hy_zero] at hy_pos
  have hssubset :
      Finset.univ.filter (fun a ↦ 0 < y a) ⊂ Finset.univ.filter (fun a ↦ 0 < x a) := by
    refine (Finset.ssubset_iff_of_subset hsubset).2 ?_
    exact ⟨a₀, ha₀_mem_x, ha₀_not_mem_y⟩
  exact ⟨C, μ, y, hC, hμ_pos, hy_mem, hdecomp, Finset.card_lt_card hssubset⟩

/-- If every simple circuit evaluates nonnegatively on `d`, then every
circulation does as well. -/
public theorem dot_nonneg_of_simpleCircuit_dot_nonneg
    {V A : Type*} [Fintype A] {tail head : A → V} {d : A → ℝ}
    (hsimple :
      ∀ C : Finset A, IsSimpleCircuit tail head C → 0 ≤ circuitCharacteristicVector C ⬝ᵥ d) :
    ∀ u : A → ℝ, u ∈ circulationCone tail head → 0 ≤ u ⬝ᵥ d := by
  classical
  let supportCard : (A → ℝ) → ℕ :=
    fun u ↦ (Finset.univ.filter fun a ↦ 0 < u a).card
  have hmain :
      ∀ n : ℕ, ∀ u : A → ℝ, u ∈ circulationCone tail head →
        supportCard u = n → 0 ≤ u ⬝ᵥ d := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih u hu hcard
    by_cases hu_zero : u = 0
    · simp [hu_zero]
    · rcases exists_circuit_subtraction_of_ne_zero hu hu_zero with
        ⟨C, μ, y, hC, hμ_pos, hy_mem, hdecomp, hy_card_lt⟩
      have hz_nonneg : 0 ≤ (μ • circuitCharacteristicVector C) ⬝ᵥ d := by
        have hC_eval : 0 ≤ circuitCharacteristicVector C ⬝ᵥ d := hsimple C hC
        calc
          0 ≤ μ * (circuitCharacteristicVector C ⬝ᵥ d) := by
            exact mul_nonneg (le_of_lt hμ_pos) hC_eval
          _ = (μ • circuitCharacteristicVector C) ⬝ᵥ d := by
            simp [dotProduct, Pi.smul_apply, Finset.mul_sum, mul_left_comm, mul_comm]
      have hy_nonneg : 0 ≤ y ⬝ᵥ d := by
        exact ih (supportCard y) (by rwa [← hcard]) y hy_mem rfl
      have hu_eval :
          u ⬝ᵥ d = y ⬝ᵥ d + (μ • circuitCharacteristicVector C) ⬝ᵥ d := by
        calc
          u ⬝ᵥ d = (y + μ • circuitCharacteristicVector C) ⬝ᵥ d := by rw [hdecomp]
          _ = y ⬝ᵥ d + (μ • circuitCharacteristicVector C) ⬝ᵥ d := by
              exact add_dotProduct y (μ • circuitCharacteristicVector C) d
      linarith
  intro u hu
  exact hmain (supportCard u) u hu rfl

end NetworkFlow
