/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.NetworkFlow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Source–sink flows and cuts

A source–sink flow is a nonnegative arc vector that conserves flow away
from the two terminals. Its net outflow at the source equals the net flow
across each cut separating the terminals. For a feasible flow this is
bounded by the outgoing capacity of the cut. Equality holds exactly when
every outgoing cut arc is saturated and every incoming cut arc has zero
flow, certifying a maximum flow and a minimum cut.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 4.3.3.
-/

public section

noncomputable section

open scoped BigOperators

namespace NetworkFlow

variable {V A : Type*} [Fintype A]

/-- An `s,t`-flow is a nonnegative arc vector satisfying flow
conservation at every vertex other than `s` and `t`. -/
@[mk_iff isSTFlow_iff]
class IsSTFlow (tail head : A → V) (s t : V) (x : A → ℝ) : Prop where
  /-- Every arc value of an `s,t`-flow is nonnegative. -/
  nonneg (e : A) : 0 ≤ x e
  /-- Flow is conserved at every vertex other than `s` and `t`. -/
  conservation (v : V) (hs : v ≠ s) (ht : v ≠ t) :
    incoming head x v = outgoing tail x v

/-- The value of an `s,t`-flow is the net flow leaving the source
vertex `s`. -/
@[expose]
def stFlowValue (tail head : A → V) (s : V) (x : A → ℝ) : ℝ :=
  outgoing tail x s - incoming head x s

/-- The net imbalance at a vertex is incoming flow minus
outgoing flow. -/
@[expose]
def vertexBalance (tail head : A → V) (x : A → ℝ) (v : V) : ℝ :=
  incoming head x v - outgoing tail x v

/-- The vertices incident to at least one arc. -/
abbrev incidentVertexSupport (tail head : A → V) : Finset V :=
  circuitVertices tail head Finset.univ

/-- The tail of every arc belongs to the incident vertex support. -/
theorem tail_mem_incidentVertexSupport (tail head : A → V) (a : A) :
    tail a ∈ incidentVertexSupport tail head :=
  (mem_circuitVertices_iff tail head Finset.univ (tail a)).2 <|
    (mem_circuitVertexSet_iff tail head Finset.univ (tail a)).2
      ⟨a, Finset.mem_univ a, Or.inl rfl⟩

/-- The head of every arc belongs to the incident vertex support. -/
theorem head_mem_incidentVertexSupport (tail head : A → V) (a : A) :
    head a ∈ incidentVertexSupport tail head :=
  (mem_circuitVertices_iff tail head Finset.univ (head a)).2 <|
    (mem_circuitVertexSet_iff tail head Finset.univ (head a)).2
      ⟨a, Finset.mem_univ a, Or.inr rfl⟩

/-- A vertex with no incident arc has zero balance. -/
private lemma vertexBalance_eq_zero_of_not_incident {tail head : A → V} {x : A → ℝ} {v : V}
    (hv : v ∉ incidentVertexSupport tail head) :
    vertexBalance tail head x v = 0 := by
  classical
  have h_incoming : incomingArcs head v = ∅ := by
    ext e
    constructor
    · intro he
      have hev : head e = v := mem_incomingArcs_iff.mp he
      have hmem : v ∈ incidentVertexSupport tail head := by
        change v ∈ circuitVertices tail head Finset.univ
        apply (mem_circuitVertices_iff tail head Finset.univ v).2
        exact (mem_circuitVertexSet_iff tail head Finset.univ v).2 ⟨e, Finset.mem_univ _, Or.inr hev⟩
      exact (hv hmem).elim
    · simp
  have h_outgoing : outgoingArcs tail v = ∅ := by
    ext e
    constructor
    · intro he
      have hev : tail e = v := mem_outgoingArcs_iff.mp he
      have hmem : v ∈ incidentVertexSupport tail head := by
        change v ∈ circuitVertices tail head Finset.univ
        apply (mem_circuitVertices_iff tail head Finset.univ v).2
        exact (mem_circuitVertexSet_iff tail head Finset.univ v).2 ⟨e, Finset.mem_univ _, Or.inl hev⟩
      exact (hv hmem).elim
    · simp
  simp [vertexBalance, incoming_def, outgoing_def, h_incoming, h_outgoing]

/-- Summing incoming flow over the incident support counts
each arc exactly once, at its head. -/
private lemma sum_incoming_over_incidentSupport
    {tail head : A → V} {x : A → ℝ} :
    Finset.sum (incidentVertexSupport tail head) (incoming head x) = ∑ e, x e := by
  classical
  apply Finset.sum_fiberwise_of_maps_to (g := head) (s := Finset.univ) (f := x)
  intro e he
  apply (mem_circuitVertices_iff tail head Finset.univ _).2
  exact (mem_circuitVertexSet_iff tail head Finset.univ _).2 ⟨e, he, Or.inr rfl⟩

/-- Summing outgoing flow over the incident support counts
each arc exactly once, at its tail. -/
private lemma sum_outgoing_over_incidentSupport
    {tail head : A → V} {x : A → ℝ} :
    Finset.sum (incidentVertexSupport tail head) (outgoing tail x) = ∑ e, x e := by
  classical
  apply Finset.sum_fiberwise_of_maps_to (g := tail) (s := Finset.univ) (f := x)
  intro e he
  apply (mem_circuitVertices_iff tail head Finset.univ _).2
  exact (mem_circuitVertexSet_iff tail head Finset.univ _).2 ⟨e, he, Or.inl rfl⟩

/-- The total vertex balance on the true incident support
vanishes. -/
private lemma sum_vertexBalance_over_incidentSupport
    {tail head : A → V} {x : A → ℝ} :
    Finset.sum (incidentVertexSupport tail head) (vertexBalance tail head x) = 0 := by
  -- Rewrite the total balance as incoming total minus outgoing total.
  change Finset.sum (incidentVertexSupport tail head)
    (fun v ↦ incoming head x v - outgoing tail x v) = 0
  rw [Finset.sum_sub_distrib,
    sum_incoming_over_incidentSupport,
    sum_outgoing_over_incidentSupport]
  simp

/-- Inserting `s` and `t` does not change the total balance
sum once nonincident vertices are discarded. -/
private lemma sum_vertexBalance_insert_terminals [DecidableEq V]
    {s t : V} {tail head : A → V} {x : A → ℝ} :
    Finset.sum (insert s (insert t (incidentVertexSupport tail head)))
      (vertexBalance tail head x) =
      Finset.sum (incidentVertexSupport tail head) (vertexBalance tail head x) := by
  classical
  -- Restrict the enlarged relevant set back to the actual incident support.
  refine (Finset.sum_subset ?_ ?_).symm
  · intro v hv
    simp [hv]
  · intro v hv_relevant hv_not_support
    exact vertexBalance_eq_zero_of_not_incident hv_not_support

/-- The total vertex imbalance on the relevant finite support
vanishes. -/
private lemma sum_vertexBalance_insert_terminals_eq_zero [DecidableEq V]
    {s t : V} {tail head : A → V} {x : A → ℝ} :
    Finset.sum (insert s (insert t (incidentVertexSupport tail head)))
      (vertexBalance tail head x) = 0 := by
  -- First remove the vertices that were inserted only to cover the source and sink.
  rw [sum_vertexBalance_insert_terminals]
  -- Then apply the global conservation identity on the incident support itself.
  exact sum_vertexBalance_over_incidentSupport

/-- For an `s,t`-flow, the net flow leaving `s` equals the net flow
entering `t`. -/
theorem stFlowValue_eq_sinkBalance {tail head : A → V} {s t : V} {x : A → ℝ}
    (hx : IsSTFlow tail head s t x) :
    stFlowValue tail head s x = incoming head x t - outgoing tail x t := by
  classical
  let b : V → ℝ := vertexBalance tail head x
  let R : Finset V := insert s (insert t (incidentVertexSupport tail head))
  have h_total : Finset.sum R b = 0 := by
    have h : Finset.sum (insert s (insert t (incidentVertexSupport tail head)))
        (vertexBalance tail head x) = 0 := sum_vertexBalance_insert_terminals_eq_zero
    simpa [b, R] using h
  have h_source :
      stFlowValue tail head s x = -b s := by
    simp [stFlowValue, b, vertexBalance, sub_eq_add_neg]
  by_cases hst : s = t
  · subst hst
    have hs_mem : s ∈ R := by
      simp [R]
    have h_split :
        b s + Finset.sum (R.erase s) b = 0 := by
      rw [Finset.add_sum_erase R b hs_mem, h_total]
    have h_rest :
        Finset.sum (R.erase s) b = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv_ne_s : v ≠ s := (Finset.mem_erase.mp hv).1
      simpa [b, vertexBalance] using sub_eq_zero.mpr (hx.conservation v hv_ne_s hv_ne_s)
    have hb_source : b s = 0 := by
      simpa [h_rest] using h_split
    calc
      stFlowValue tail head s x = -b s := h_source
      _ = 0 := by simp [hb_source]
      _ = b s := by simp [hb_source]
      _ = incoming head x s - outgoing tail x s := by
            simp [b, vertexBalance]
  · have hs_mem : s ∈ R := by
      simp [R]
    have hts : t ≠ s := fun h ↦ hst h.symm
    have ht_mem : t ∈ R.erase s := by
      simp [R, hts]
    have h_split_source :
        b s + Finset.sum (R.erase s) b = 0 := by
      rw [Finset.add_sum_erase R b hs_mem, h_total]
    have h_middle :
        Finset.sum ((R.erase s).erase t) b = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv_ne_t : v ≠ t := (Finset.mem_erase.mp hv).1
      have hv_mem_erase_s : v ∈ R.erase s := (Finset.mem_erase.mp hv).2
      have hv_ne_s : v ≠ s := (Finset.mem_erase.mp hv_mem_erase_s).1
      simpa [b, vertexBalance] using sub_eq_zero.mpr (hx.conservation v hv_ne_s hv_ne_t)
    have h_split_sink :
        b t + Finset.sum ((R.erase s).erase t) b = Finset.sum (R.erase s) b :=
      Finset.add_sum_erase (R.erase s) b ht_mem
    have h_rest_as_sink :
        Finset.sum (R.erase s) b = b t := by
      simpa [h_middle] using h_split_sink.symm
    have hb_relation : -b s = b t := by
      have h_source_sink : b s + b t = 0 := by
        simpa [h_rest_as_sink] using h_split_source
      have ht_eq : b t = -b s := eq_neg_of_add_eq_zero_right h_source_sink
      simpa [eq_comm] using ht_eq
    calc
      stFlowValue tail head s x = -b s := h_source
      _ = b t := hb_relation
      _ = incoming head x t - outgoing tail x t := by
            simp [b, vertexBalance]

/-- A feasible `s,t`-flow with respect to capacities `c` is an
`s,t`-flow whose arc values stay between `0` and `c`. -/
@[mk_iff isFeasibleSTFlow_iff]
class IsFeasibleSTFlow (tail head : A → V) (s t : V) (c x : A → ℝ) : Prop
    extends IsSTFlow tail head s t x where
  /-- Every flow value is bounded above by the corresponding capacity. -/
  le_capacity (e : A) : x e ≤ c e

/-- A feasible `s,t`-flow forces the capacities to be nonnegative. -/
theorem IsFeasibleSTFlow.capacity_nonneg {tail head : A → V} {s t : V} {c x : A → ℝ}
    (hx : IsFeasibleSTFlow tail head s t c x) (e : A) :
    0 ≤ c e :=
  le_trans (hx.nonneg e) (hx.le_capacity e)

/-- The value of a feasible flow is at most the total capacity of the arcs leaving its source. -/
theorem stFlowValue_le_totalOutgoingCapacity
    (tail head : A → V) (s t : V) (c x : A → ℝ)
    (hx : IsFeasibleSTFlow tail head s t c x) :
    stFlowValue tail head s x ≤ (outgoingArcs tail s).sum c := by
  rw [stFlowValue, outgoing_def, incoming_def]
  exact (sub_le_self _ (Finset.sum_nonneg fun e _ ↦ hx.nonneg e)).trans
    (Finset.sum_le_sum fun e _ ↦ hx.le_capacity e)

/-- Under source and sink conservation as well, an `s,t`-flow is an ordinary circulation. -/
theorem IsSTFlow.toIsCirculation {tail head : A → V} {s t : V} {x : A → ℝ}
    (hx : IsSTFlow tail head s t x)
    (hs : incoming head x s = outgoing tail x s)
    (ht : incoming head x t = outgoing tail x t) :
    IsCirculation tail head x := by
  refine
    { flow_conservation := ?_
      nonneg := hx.nonneg }
  intro v
  by_cases hvs : v = s
  · simpa [hvs] using hs
  · by_cases hvt : v = t
    · simpa [hvt] using ht
    · exact hx.conservation v hvs hvt

/-- An `s,t`-flow is integral when each arc value is an integer. -/
@[expose]
def IsIntegralSTFlow (x : A → ℝ) : Prop :=
  ∀ e, ∃ z : ℤ, x e = (z : ℝ)

/-- A vertex subset `S` determines an `s,t`-cut side when it
contains `s` and excludes `t`. -/
@[expose]
def IsSTCutSide (s t : V) (S : Set V) : Prop :=
  s ∈ S ∧ t ∉ S

/-- The incoming arcs of the cut determined by the vertex subset `S`. -/
@[expose]
def incomingCutArcs (tail head : A → V) (S : Set V) : Finset A := by
  classical
  exact (Finset.univ.filter fun e ↦ tail e ∉ S).filter fun e ↦ head e ∈ S

/-- An arc lies in `incomingCutArcs tail head S` exactly when it enters `S` from its complement. -/
@[simp] theorem mem_incomingCutArcs_iff {tail head : A → V} {S : Set V} {e : A} :
    e ∈ incomingCutArcs tail head S ↔ tail e ∉ S ∧ head e ∈ S := by
  classical
  simp [incomingCutArcs]

/-- The arcs of the cut determined by `S` are the arcs leaving `S`
and entering its complement. -/
@[expose]
def outgoingCutArcs (tail head : A → V) (S : Set V) : Finset A := by
  classical
  exact (Finset.univ.filter fun e ↦ tail e ∈ S).filter fun e ↦ head e ∉ S

/-- An arc lies in `outgoingCutArcs tail head S` exactly when it leaves `S` and enters its
complement. -/
@[simp] theorem mem_outgoingCutArcs_iff {tail head : A → V} {S : Set V} {e : A} :
    e ∈ outgoingCutArcs tail head S ↔ tail e ∈ S ∧ head e ∉ S := by
  classical
  simp [outgoingCutArcs]

/-- The capacity of the cut determined by `S` is the sum of the
capacities of the arcs in `outgoingCutArcs tail head S`. -/
@[expose]
def cutCapacity (tail head : A → V) (c : A → ℝ) (S : Set V) : ℝ :=
  (outgoingCutArcs tail head S).sum c

/-- For any real arc weights, the total vertex balance on a finite side is the incoming
cut weight minus the outgoing cut weight. -/
theorem sum_vertexBalance_eq_cut_difference
    (tail head : A → V) (weight : A → ℝ) (X : Finset V) :
    Finset.sum X (vertexBalance tail head weight) =
      Finset.sum (incomingCutArcs tail head X) weight -
        Finset.sum (outgoingCutArcs tail head X) weight := by
  classical
  let internal : Finset A := Finset.univ.filter fun a ↦ tail a ∈ X ∧ head a ∈ X
  have hIncoming :
      Finset.sum X (incoming head weight) =
        Finset.sum (Finset.univ.filter fun a ↦ head a ∈ X) weight := by
    -- Reindex incoming flow by the head fibers over `X`.
    calc
      Finset.sum X (incoming head weight) =
          Finset.sum X
            (fun v ↦ Finset.sum (Finset.univ.filter fun a ↦ head a = v) weight) := by
            rfl
      _ = Finset.sum (Finset.univ.filter fun a ↦ head a ∈ X) weight := by
            simpa using Finset.sum_fiberwise_eq_sum_filter
              (Finset.univ : Finset A) X head weight
  have hOutgoing :
      Finset.sum X (outgoing tail weight) =
        Finset.sum (Finset.univ.filter fun a ↦ tail a ∈ X) weight := by
    -- Reindex outgoing flow by the tail fibers over `X`.
    calc
      Finset.sum X (outgoing tail weight) =
          Finset.sum X
            (fun v ↦ Finset.sum (Finset.univ.filter fun a ↦ tail a = v) weight) := by
            rfl
      _ = Finset.sum (Finset.univ.filter fun a ↦ tail a ∈ X) weight := by
            simpa using Finset.sum_fiberwise_eq_sum_filter
              (Finset.univ : Finset A) X tail weight
  have hIncomingSplit :
      Finset.sum (Finset.univ.filter fun a ↦ head a ∈ X) weight =
        Finset.sum internal weight + Finset.sum (incomingCutArcs tail head X) weight := by
    -- Separate internal arcs from arcs entering `X`.
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ.filter fun a ↦ head a ∈ X)
      (p := fun a ↦ tail a ∈ X) (f := weight)]
    simp [internal, incomingCutArcs, Finset.filter_filter, and_comm]
  have hOutgoingSplit :
      Finset.sum (Finset.univ.filter fun a ↦ tail a ∈ X) weight =
        Finset.sum internal weight + Finset.sum (outgoingCutArcs tail head X) weight := by
    -- Separate internal arcs from arcs leaving `X`.
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ.filter fun a ↦ tail a ∈ X)
      (p := fun a ↦ head a ∈ X) (f := weight)]
    simp [internal, outgoingCutArcs, Finset.filter_filter]
  -- Cancel the internal-arc contribution after rewriting both vertex sums.
  change Finset.sum X (fun v ↦ incoming head weight v - outgoing tail weight v) = _
  rw [Finset.sum_sub_distrib, hIncoming, hOutgoing, hIncomingSplit, hOutgoingSplit]
  ring

/-- A feasible `s,t`-flow is maximum when every other feasible `s,t`-flow has no larger value. -/
@[mk_iff isMaximumSTFlow_iff]
class IsMaximumSTFlow
    (tail head : A → V) (s t : V) (c x : A → ℝ) : Prop
    extends IsFeasibleSTFlow tail head s t c x where
  /-- Every feasible comparison flow has value at most the value of `x`. -/
  le_st_flow_value (y : A → ℝ) (hy : IsFeasibleSTFlow tail head s t c y) :
    stFlowValue tail head s y ≤ stFlowValue tail head s x

/-- A maximum `s,t`-flow is, in particular, feasible. -/
theorem IsMaximumSTFlow.isFeasibleSTFlow {tail head : A → V} {s t : V} {c x : A → ℝ}
    (hx : IsMaximumSTFlow tail head s t c x) :
    IsFeasibleSTFlow tail head s t c x :=
  hx.toIsFeasibleSTFlow

/-- A feasible `s,t`-flow is an integral maximum flow when it is both maximum and integral. -/
class IsIntegralMaximumSTFlow
    (tail head : A → V) (s t : V) (c x : A → ℝ) : Prop where
  /-- The flow is maximum among feasible flows. -/
  isMaximumSTFlow : IsMaximumSTFlow tail head s t c x
  /-- Every arc value of the flow is integral. -/
  isIntegralSTFlow : IsIntegralSTFlow x

/-- An integral maximum flow is a maximum flow. -/
instance IsIntegralMaximumSTFlow.instIsMaximumSTFlow
    {tail head : A → V} {s t : V} {c x : A → ℝ}
    [hx : IsIntegralMaximumSTFlow tail head s t c x] :
    IsMaximumSTFlow tail head s t c x :=
  hx.isMaximumSTFlow

/-- Every arc value of an integral maximum flow is an integer. -/
theorem IsIntegralMaximumSTFlow.isIntegral
    {tail head : A → V} {s t : V} {c x : A → ℝ}
    (hx : IsIntegralMaximumSTFlow tail head s t c x) :
    IsIntegralSTFlow x :=
  hx.isIntegralSTFlow

/-- An `s,t`-cut side is minimum when its capacity is at most the capacity of every other
`s,t`-cut side. -/
@[mk_iff isMinimumSTCut_iff]
class IsMinimumSTCut
    (tail head : A → V) (c : A → ℝ) (s t : V) (S : Set V) : Prop
    extends IsSTCutSide s t S where
  /-- Every comparison `s,t`-cut side has capacity at least the capacity of `S`. -/
  le_cut_capacity (T : Set V) (hT : IsSTCutSide s t T) :
    cutCapacity tail head c S ≤ cutCapacity tail head c T

/-- A minimum `s,t`-cut is, in particular, an `s,t`-cut side. -/
theorem IsMinimumSTCut.isSTCutSide {tail head : A → V} {c : A → ℝ} {s t : V} {S : Set V}
    (hS : IsMinimumSTCut tail head c s t S) :
    IsSTCutSide s t S := by
  exact hS.toAnd

/-- The finite support of a cut side consists of the source together with the incident vertices
that belong to `S`. -/
private abbrev cutSideVertices (tail head : A → V) (s : V) (S : Set V) : Finset V := by
  classical
  exact insert s ((incidentVertexSupport tail head).filter fun v ↦ v ∈ S)

/-- Among incident vertices, membership in the finite support of an `s,t`-cut side is equivalent
to membership in `S`. -/
private lemma mem_cutSideVertices_iff_of_incident
    {tail head : A → V} {s t : V} {S : Set V} (hS : IsSTCutSide s t S)
    {v : V} (hv : v ∈ incidentVertexSupport tail head) :
    v ∈ cutSideVertices tail head s S ↔ v ∈ S := by
  classical
  simp only [cutSideVertices, Finset.mem_insert, Finset.mem_filter, hv, true_and]
  exact ⟨fun h ↦ h.elim (fun hvs ↦ hvs.symm ▸ hS.1) id, Or.inr⟩

/-- Summing vertex balances over the finite support of an `s,t`-cut side leaves only the
source imbalance. -/
private lemma sum_vertexBalance_cutSideVertices_eq_neg_stFlowValue
    (tail head : A → V) (x : A → ℝ) (s t : V) (S : Set V)
    (hx : IsSTFlow tail head s t x) (hS : IsSTCutSide s t S) :
    (cutSideVertices tail head s S).sum (vertexBalance tail head x) =
      -stFlowValue tail head s x := by
  classical
  let R := cutSideVertices tail head s S
  have hs : s ∈ R := by simp [R, cutSideVertices]
  have hrest : (R.erase s).sum (vertexBalance tail head x) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    obtain ⟨hvs, hvR⟩ := Finset.mem_erase.mp hv
    have hvS : v ∈ S := by
      simpa [R, cutSideVertices, hvs] using
        (Finset.mem_filter.mp ((Finset.mem_insert.mp hvR).resolve_left hvs)).2
    have hvt : v ≠ t := fun h ↦ hS.2 (h ▸ hvS)
    exact sub_eq_zero.mpr (hx.conservation v hvs hvt)
  change R.sum (vertexBalance tail head x) = _
  rw [← Finset.add_sum_erase R (vertexBalance tail head x) hs, hrest, add_zero]
  simp [vertexBalance, stFlowValue]

/-- The value of an `s,t`-flow is the total flow leaving an `s,t`-cut side minus the
total flow entering it. -/
theorem stFlowValue_eq_cutFlowDifference
    (tail head : A → V) (x : A → ℝ) (s t : V) (S : Set V)
    (hx : IsSTFlow tail head s t x) (hS : IsSTCutSide s t S) :
    stFlowValue tail head s x =
      (outgoingCutArcs tail head S).sum x - (incomingCutArcs tail head S).sum x := by
  let R := cutSideVertices tail head s S
  have htail (e : A) : tail e ∈ R ↔ tail e ∈ S :=
    mem_cutSideVertices_iff_of_incident hS (tail_mem_incidentVertexSupport tail head e)
  have hhead (e : A) : head e ∈ R ↔ head e ∈ S :=
    mem_cutSideVertices_iff_of_incident hS (head_mem_incidentVertexSupport tail head e)
  have hOut : outgoingCutArcs tail head (R : Set V) = outgoingCutArcs tail head S := by
    ext e
    simp only [mem_outgoingCutArcs_iff, Finset.mem_coe, htail, hhead]
  have hIn : incomingCutArcs tail head (R : Set V) = incomingCutArcs tail head S := by
    ext e
    simp only [mem_incomingCutArcs_iff, Finset.mem_coe, htail, hhead]
  have hbalance := sum_vertexBalance_eq_cut_difference tail head x R
  rw [hIn, hOut, sum_vertexBalance_cutSideVertices_eq_neg_stFlowValue tail head x s t S hx hS]
    at hbalance
  rw [← neg_neg (stFlowValue tail head s x), hbalance, neg_sub]

/-- The gap between cut capacity and feasible flow value is the unused capacity on outgoing
cut arcs plus the flow entering the cut side. -/
theorem cutCapacity_sub_stFlowValue_eq_cutSlack
    (tail head : A → V) (c x : A → ℝ) (s t : V) (S : Set V)
    (hx : IsFeasibleSTFlow tail head s t c x) (hS : IsSTCutSide s t S) :
    cutCapacity tail head c S - stFlowValue tail head s x =
      (outgoingCutArcs tail head S).sum (fun e ↦ c e - x e) +
        (incomingCutArcs tail head S).sum x := by
  rw [cutCapacity, stFlowValue_eq_cutFlowDifference tail head x s t S hx.toIsSTFlow hS,
    Finset.sum_sub_distrib]
  ring

/-- The nonnegative cut slack of a feasible flow vanishes exactly when all outgoing cut arcs are
saturated and all incoming cut arcs carry zero flow. -/
private lemma cutSlack_eq_zero_iff
    (tail head : A → V) (c x : A → ℝ) (s t : V) (S : Set V)
    (hx : IsFeasibleSTFlow tail head s t c x) :
    (outgoingCutArcs tail head S).sum (fun e ↦ c e - x e) +
        (incomingCutArcs tail head S).sum x = 0 ↔
      (∀ e ∈ outgoingCutArcs tail head S, x e = c e) ∧
        ∀ e ∈ incomingCutArcs tail head S, x e = 0 := by
  have hOutNonneg : 0 ≤ (outgoingCutArcs tail head S).sum (fun e ↦ c e - x e) :=
    Finset.sum_nonneg fun e _ ↦ sub_nonneg.mpr (hx.le_capacity e)
  have hInNonneg : 0 ≤ (incomingCutArcs tail head S).sum x :=
    Finset.sum_nonneg fun e _ ↦ hx.nonneg e
  rw [add_eq_zero_iff_of_nonneg hOutNonneg hInNonneg,
    Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ sub_nonneg.mpr (hx.le_capacity e)),
    Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ hx.nonneg e)]
  simp only [sub_eq_zero, eq_comm (a := c _)]

/-- A feasible `s,t`-flow has value at most the capacity of any `s,t`-cut side. -/
theorem stFlowValue_le_cutCapacity
    (tail head : A → V) (c x : A → ℝ) (s t : V) (S : Set V)
    (hx : IsFeasibleSTFlow tail head s t c x) (hS : IsSTCutSide s t S) :
    stFlowValue tail head s x ≤ cutCapacity tail head c S := by
  apply sub_nonneg.mp
  rw [cutCapacity_sub_stFlowValue_eq_cutSlack tail head c x s t S hx hS]
  exact add_nonneg
    (Finset.sum_nonneg fun e _ ↦ sub_nonneg.mpr (hx.le_capacity e))
    (Finset.sum_nonneg fun e _ ↦ hx.nonneg e)

/-- A feasible `s,t`-flow attains the capacity of an `s,t`-cut side exactly when it saturates
every outgoing cut arc and sends zero flow along every incoming cut arc. -/
theorem stFlowValue_eq_cutCapacity_iff
    (tail head : A → V) (c x : A → ℝ) (s t : V) (S : Set V)
    (hx : IsFeasibleSTFlow tail head s t c x) (hS : IsSTCutSide s t S) :
    stFlowValue tail head s x = cutCapacity tail head c S ↔
      (∀ e ∈ outgoingCutArcs tail head S, x e = c e) ∧
        ∀ e ∈ incomingCutArcs tail head S, x e = 0 := by
  rw [eq_comm, ← sub_eq_zero,
    cutCapacity_sub_stFlowValue_eq_cutSlack tail head c x s t S hx hS]
  exact cutSlack_eq_zero_iff tail head c x s t S hx

/-- A feasible `s,t`-flow that attains the capacity of an `s,t`-cut side is a maximum flow. -/
theorem isMaximumSTFlow_of_stFlowValue_eq_cutCapacity
    (tail head : A → V) (c x : A → ℝ) (s t : V) (S : Set V)
    (hx : IsFeasibleSTFlow tail head s t c x) (hS : IsSTCutSide s t S)
    (heq : stFlowValue tail head s x = cutCapacity tail head c S) :
    IsMaximumSTFlow tail head s t c x := by
  refine { toIsFeasibleSTFlow := hx, le_st_flow_value := ?_ }
  intro y hy
  rw [heq]
  exact stFlowValue_le_cutCapacity tail head c y s t S hy hS

/-- An `s,t`-cut side whose capacity is attained by a feasible `s,t`-flow has minimum
capacity among `s,t`-cut sides. -/
theorem isMinimumSTCut_of_stFlowValue_eq_cutCapacity
    (tail head : A → V) (c x : A → ℝ) (s t : V) (S : Set V)
    (hx : IsFeasibleSTFlow tail head s t c x) (hS : IsSTCutSide s t S)
    (heq : stFlowValue tail head s x = cutCapacity tail head c S) :
    IsMinimumSTCut tail head c s t S := by
  refine { toAnd := hS, le_cut_capacity := ?_ }
  intro T hT
  rw [← heq]
  exact stFlowValue_le_cutCapacity tail head c x s t T hx hT

end NetworkFlow
