/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.NetworkFlow.LowerBound
import ReasLib.Optimization.NetworkFlow.MaxFlowMinCut
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Circulations with lower and upper bounds

A bounded circulation conserves flow at every vertex and satisfies both arc
bounds. When the lower bound is at most the upper bound on every arc, such
a circulation exists exactly when the sum of the lower bounds entering
each vertex subset is at most the sum of the upper bounds leaving it. The
sufficiency proof uses max-flow min-cut on an auxiliary network.
-/

public section

noncomputable section

namespace NetworkFlow

variable {V A : Type} [Fintype A]

/-- The bounded circulations of a directed network are the arc vectors whose incoming and
outgoing flows agree at every vertex and which lie between the given bounds coordinatewise. -/
@[expose]
def boundedCirculations (tail head : A → V) (ℓ u : A → ℝ) : Set (A → ℝ) :=
  {x | (∀ v : V, incoming head x v = outgoing tail x v) ∧ ℓ ≤ x ∧ x ≤ u}

/-- An arc vector is a bounded circulation exactly when it conserves flow at every vertex and
lies between the lower and upper bounds on every arc. -/
theorem mem_boundedCirculations_iff {tail head : A → V} {ℓ u x : A → ℝ} :
    x ∈ boundedCirculations tail head ℓ u ↔
      (∀ v : V, incoming head x v = outgoing tail x v) ∧ ℓ ≤ x ∧ x ≤ u :=
  Iff.rfl

private lemma incomingCutArcs_eq_filter (tail head : A → V) (X : Finset V) :
    incomingCutArcs tail head X =
      (by classical exact Finset.univ.filter fun a ↦ tail a ∉ X ∧ head a ∈ X) := by
  classical
  ext a
  simp

private lemma outgoingCutArcs_eq_filter (tail head : A → V) (X : Finset V) :
    outgoingCutArcs tail head X =
      (by classical exact Finset.univ.filter fun a ↦ tail a ∈ X ∧ head a ∉ X) := by
  classical
  ext a
  simp

/-- Summing the vertex-balance equations over a finite side shows that the total flow entering
the side equals the total flow leaving it. -/
private lemma cutBalance_of_conservation (tail head : A → V) (x : A → ℝ)
    (hbalance : ∀ v : V, incoming head x v = outgoing tail x v) (X : Finset V) :
    Finset.sum (incomingCutArcs tail head X) x =
      Finset.sum (outgoingCutArcs tail head X) x := by
  have hzero : Finset.sum X (vertexBalance tail head x) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    simp [vertexBalance, hbalance v]
  rw [sum_vertexBalance_eq_cut_difference] at hzero
  exact sub_eq_zero.mp hzero

private def supportedCutSide (tail head : A → V) (X : Set V) : Finset V :=
  let _ : DecidablePred fun v : V ↦ v ∈ X := Classical.decPred _
  (incidentVertexSupport tail head).filter fun v ↦ v ∈ X

private lemma incomingCutArcs_eq_supportedCutSide (tail head : A → V) (X : Set V) :
    incomingCutArcs tail head X = incomingCutArcs tail head (supportedCutSide tail head X) := by
  classical
  rw [incomingCutArcs_eq_filter]
  ext a
  simp [supportedCutSide, tail_mem_incidentVertexSupport tail head a,
    head_mem_incidentVertexSupport tail head a]

private lemma outgoingCutArcs_eq_supportedCutSide (tail head : A → V) (X : Set V) :
    outgoingCutArcs tail head X = outgoingCutArcs tail head (supportedCutSide tail head X) := by
  classical
  rw [outgoingCutArcs_eq_filter]
  ext a
  simp [supportedCutSide, tail_mem_incidentVertexSupport tail head a,
    head_mem_incidentVertexSupport tail head a]

/-- For a bounded circulation, the incoming lower bounds sum to at most the outgoing upper
bounds on every vertex subset. -/
theorem cutCondition_of_mem_boundedCirculations
    (tail head : A → V) (ℓ u x : A → ℝ)
    (hx : x ∈ boundedCirculations tail head ℓ u) (X : Set V) :
    Finset.sum (incomingCutArcs tail head X) ℓ ≤ Finset.sum (outgoingCutArcs tail head X) u := by
  obtain ⟨hbalance, hℓx, hxu⟩ := mem_boundedCirculations_iff.mp hx
  rw [incomingCutArcs_eq_supportedCutSide tail head X,
    outgoingCutArcs_eq_supportedCutSide tail head X]
  calc
    _ ≤ Finset.sum (incomingCutArcs tail head (supportedCutSide tail head X)) x :=
      Finset.sum_le_sum fun a _ ↦ hℓx a
    _ = Finset.sum (outgoingCutArcs tail head (supportedCutSide tail head X)) x :=
      cutBalance_of_conservation tail head x hbalance (supportedCutSide tail head X)
    _ ≤ _ := Finset.sum_le_sum fun a _ ↦ hxu a

private lemma flowBalance_of_not_mem_incidentVertexSupport
    (tail head : A → V) (x : A → ℝ) {v : V} (hv : v ∉ incidentVertexSupport tail head) :
    incoming head x v = outgoing tail x v := by
  have hin : incomingArcs head v = ∅ := by
    ext a
    simp only [mem_incomingArcs_iff, Finset.notMem_empty, iff_false]
    intro ha
    exact hv (ha ▸ head_mem_incidentVertexSupport tail head a)
  have hout : outgoingArcs tail v = ∅ := by
    ext a
    simp only [mem_outgoingArcs_iff, Finset.notMem_empty, iff_false]
    intro ha
    exact hv (ha ▸ tail_mem_incidentVertexSupport tail head a)
  simp [incoming_def, outgoing_def, hin, hout]

/-- For pointwise ordered arc bounds, a bounded circulation exists if and only if the incoming
lower bounds sum to at most the outgoing upper bounds on every vertex subset. -/
theorem boundedCirculations_nonempty_iff_cutCondition
    (tail head : A → V) (ℓ u : A → ℝ) (hℓu : ∀ a, ℓ a ≤ u a) :
    Set.Nonempty (boundedCirculations tail head ℓ u) ↔
      ∀ X : Set V, Finset.sum (incomingCutArcs tail head X) ℓ ≤
        Finset.sum (outgoingCutArcs tail head X) u := by
  constructor
  · intro hx
    rcases hx with ⟨x, hx⟩
    exact cutCondition_of_mem_boundedCirculations tail head ℓ u x hx
  · intro hcut
    let tail' := LowerBound.tail tail head
    let head' := LowerBound.head tail head
    let cap' := LowerBound.capacity tail head ℓ u
    have hst : (LowerBound.Vertex.source : LowerBound.Vertex V) ≠ LowerBound.Vertex.sink := by
      simp
    obtain ⟨f, S, hmax, hmin, hvalue⟩ := NetworkFlow.maxFlow_minCut tail' head' cap'
      (LowerBound.Vertex.source : LowerBound.Vertex V) LowerBound.Vertex.sink hst
      (LowerBound.capacity_nonneg tail head ℓ u hℓu)
    have hmin_side :
        IsSTCutSide LowerBound.Vertex.source LowerBound.Vertex.sink S :=
      hmin.isSTCutSide
    have hcut_lower :
        LowerBound.totalSourceCapacity tail head ℓ ≤
          cutCapacity tail' head' cap' S := by
      simpa [tail', head', cap'] using
        LowerBound.totalSourceCapacity_le_cutCapacity tail head ℓ u hcut S hmin_side
    have hcut_upper :
        cutCapacity tail' head' cap' S ≤ LowerBound.totalSourceCapacity tail head ℓ := by
      calc
        cutCapacity tail' head' cap' S ≤
            cutCapacity tail' head' cap'
              ({LowerBound.Vertex.source} : Set (LowerBound.Vertex V)) := by
              exact hmin.le_cut_capacity _ LowerBound.isSTCutSide_sourceSingleton
        _ = LowerBound.totalSourceCapacity tail head ℓ := by
              simpa [tail', head', cap'] using LowerBound.cutCapacity_sourceSingleton tail head ℓ u
    have hflow_value :
        stFlowValue tail' head' LowerBound.Vertex.source f = LowerBound.totalSourceCapacity tail head ℓ := by
      change stFlowValue tail' head' LowerBound.Vertex.source f =
        cutCapacity tail' head' cap' S at hvalue
      linarith [hcut_lower, hcut_upper, hvalue]
    have hfeas : IsFeasibleSTFlow tail' head' LowerBound.Vertex.source LowerBound.Vertex.sink cap' f :=
      hmax.isFeasibleSTFlow
    have hsource_eq :
        stFlowValue tail' head' LowerBound.Vertex.source f =
          cutCapacity tail' head' cap'
            ({LowerBound.Vertex.source} : Set (LowerBound.Vertex V)) := by
      rw [LowerBound.cutCapacity_sourceSingleton tail head ℓ u]
      exact hflow_value
    have hsource_sat :
        (∀ e ∈ outgoingCutArcs tail' head' ({LowerBound.Vertex.source} : Set (LowerBound.Vertex V)),
            f e = cap' e) ∧
          ∀ e ∈ incomingCutArcs tail' head' ({LowerBound.Vertex.source} : Set (LowerBound.Vertex V)),
            f e = 0 := by
      exact
        (stFlowValue_eq_cutCapacity_iff tail' head' cap' f LowerBound.Vertex.source
          LowerBound.Vertex.sink ({LowerBound.Vertex.source} : Set (LowerBound.Vertex V))
          hfeas LowerBound.isSTCutSide_sourceSingleton).1 hsource_eq
    have hfull_eq :
        stFlowValue tail' head' LowerBound.Vertex.source f =
          cutCapacity tail' head' cap' (LowerBound.fullSourceSide tail head) := by
      rw [LowerBound.cutCapacity_fullSourceSide tail head ℓ u]
      rw [hflow_value, LowerBound.totalSourceCapacity_eq_totalSinkCapacity tail head ℓ]
    have hfull_sat :
        (∀ e ∈ outgoingCutArcs tail' head' (LowerBound.fullSourceSide tail head), f e = cap' e) ∧
          ∀ e ∈ incomingCutArcs tail' head' (LowerBound.fullSourceSide tail head), f e = 0 := by
      exact
        (stFlowValue_eq_cutCapacity_iff tail' head' cap' f LowerBound.Vertex.source
          LowerBound.Vertex.sink (LowerBound.fullSourceSide tail head) hfeas
          (LowerBound.isSTCutSide_fullSourceSide tail head)).1 hfull_eq
    let y : A → ℝ := fun a ↦ f (LowerBound.originalArc a)
    let x : A → ℝ := fun a ↦ ℓ a + y a
    refine ⟨x, ?_⟩
    refine mem_boundedCirculations_iff.mpr ⟨?_, ?_, ?_⟩
    · intro v
      by_cases hv : v ∈ incidentVertexSupport tail head
      · let sv : LowerBound.SupportVertex tail head := ⟨v, hv⟩
        have hnode_balance :
            incoming head' f (LowerBound.Vertex.node v) =
              outgoing tail' f (LowerBound.Vertex.node v) := by
          exact hfeas.toIsSTFlow.conservation (LowerBound.Vertex.node v) (by simp) (by simp)
        have hsource_arc :
            f (LowerBound.sourceArc sv) = LowerBound.sourceCapacity tail head ℓ sv := by
          exact hsource_sat.1 (LowerBound.sourceArc sv) (by
            simp [LowerBound.sourceArc, tail', head', LowerBound.tail, LowerBound.head])
        have hsink_arc :
            f (LowerBound.sinkArc sv) = LowerBound.sinkCapacity tail head ℓ sv := by
          exact hfull_sat.1 (LowerBound.sinkArc sv) (by
            rw [mem_outgoingCutArcs_iff]
            change LowerBound.Vertex.node sv.1 ∈ LowerBound.fullSourceSide tail head ∧
              LowerBound.Vertex.sink ∉ LowerBound.fullSourceSide tail head
            exact ⟨Or.inr ⟨sv, rfl⟩, (LowerBound.isSTCutSide_fullSourceSide tail head).2⟩)
        have hin :
            incoming head' f (LowerBound.Vertex.node v) =
              incoming head y v + f (LowerBound.sourceArc sv) := by
          simpa [y] using LowerBound.incoming_node tail head f v hv
        have hout :
            outgoing tail' f (LowerBound.Vertex.node v) =
              outgoing tail y v + f (LowerBound.sinkArc sv) := by
          simpa [y] using LowerBound.outgoing_node tail head f v hv
        have hy_balance :
            incoming head y v + LowerBound.sourceCapacity tail head ℓ sv =
              outgoing tail y v + LowerBound.sinkCapacity tail head ℓ sv := by
          calc
            incoming head y v + LowerBound.sourceCapacity tail head ℓ sv
                = incoming head y v + f (LowerBound.sourceArc sv) := by rw [hsource_arc]
            _ = incoming head' f (LowerBound.Vertex.node v) := hin.symm
            _ = outgoing tail' f (LowerBound.Vertex.node v) := hnode_balance
            _ = outgoing tail y v + f (LowerBound.sinkArc sv) := hout
            _ = outgoing tail y v + LowerBound.sinkCapacity tail head ℓ sv := by rw [hsink_arc]
        have hcap_diff :
            LowerBound.sourceCapacity tail head ℓ sv - LowerBound.sinkCapacity tail head ℓ sv =
              incoming head ℓ v - outgoing tail ℓ v := by
          simpa [vertexBalance] using LowerBound.sourceCapacity_sub_sinkCapacity tail head ℓ sv
        have hinx :
            incoming head x v = incoming head ℓ v + incoming head y v := by
          simp only [x, incoming_def, Finset.sum_add_distrib]
        have houtx :
            outgoing tail x v = outgoing tail ℓ v + outgoing tail y v := by
          simp only [x, outgoing_def, Finset.sum_add_distrib]
        linarith
      · exact flowBalance_of_not_mem_incidentVertexSupport tail head x hv
    · intro a
      have hy_nonneg : 0 ≤ y a := hfeas.nonneg (LowerBound.originalArc a)
      change ℓ a ≤ ℓ a + y a
      linarith
    · intro a
      have hy_le : y a ≤ u a - ℓ a := hfeas.le_capacity (LowerBound.originalArc a)
      change ℓ a + y a ≤ u a
      linarith

end NetworkFlow
