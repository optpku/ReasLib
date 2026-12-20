/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.NetworkFlow.STFlow
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Auxiliary flow network for lower bounds

Subtracting an arc's lower bound leaves capacity equal to the upper bound
minus the lower bound. The lower bounds induce a net balance at each
vertex. The auxiliary network uses the positive and negative parts of
that balance as capacities on arcs from a new source and to a new sink.
The module computes the auxiliary cut capacities and proves that the total
capacity out of the source equals the total capacity into the sink.
-/

public section

noncomputable section

open scoped BigOperators

namespace NetworkFlow.LowerBound

variable {V A : Type} [Fintype A]

/-- A subtype-indexed sum selected by equality with a known member reduces to that member's
summand. -/
private lemma sumIteSubtypeValue {α M : Type} [DecidableEq α] [AddCommMonoid M]
    (s : Finset α) (a : α) (ha : a ∈ s) (g : {x // x ∈ s} → M) :
    (∑ x, if a = x.1 then g x else 0) = g ⟨a, ha⟩ := by
  -- Isolate the known subtype element and show every distinct index has a different value.
  rw [Fintype.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro x hxa
    have hne : a ≠ x.1 := by
      intro hax
      apply hxa
      exact Subtype.ext hax.symm
    simp [hne]

/-- A vertex equipped with a proof that it is incident to an original arc. -/
abbrev SupportVertex (tail head : A → V) := {v : V // v ∈ incidentVertexSupport tail head}

/-- The auxiliary network has a new source, a new sink, and one node for each original vertex. -/
inductive Vertex (V : Type)
  | source
  | sink
  | node (v : V)
deriving DecidableEq

/-- The auxiliary arcs are the original arcs and one source arc and one sink arc per supported
vertex. -/
abbrev Arc (tail head : A → V) :=
  A ⊕ (SupportVertex tail head ⊕ SupportVertex tail head)

/-- The auxiliary arc from the new source to a supported vertex. -/
@[expose]
def sourceArc {tail head : A → V} (v : SupportVertex tail head) :
    Arc tail head :=
  Sum.inr <| Sum.inl v

/-- The auxiliary arc from a supported vertex to the new sink. -/
@[expose]
def sinkArc {tail head : A → V} (v : SupportVertex tail head) :
    Arc tail head :=
  Sum.inr <| Sum.inr v

/-- The auxiliary arc corresponding to a given original arc. -/
@[expose]
def originalArc {tail head : A → V} (a : A) : Arc tail head :=
  Sum.inl a

/-- The tail map on original arcs and the added source and sink arcs. -/
@[expose]
def tail (tail head : A → V) : Arc tail head → Vertex V
  | Sum.inl a => .node (tail a)
  | Sum.inr (Sum.inl _) => .source
  | Sum.inr (Sum.inr v) => .node v.1

/-- The head map on original arcs and the added source and sink arcs. -/
@[expose]
def head (tail head : A → V) : Arc tail head → Vertex V
  | Sum.inl a => .node (head a)
  | Sum.inr (Sum.inl v) => .node v.1
  | Sum.inr (Sum.inr _) => .sink

/-- The capacity from the new source to a supported vertex is the positive part of the vertex
balance of the lower bounds. -/
@[expose]
def sourceCapacity (tail head : A → V) (lower : A → ℝ)
    (v : SupportVertex tail head) : ℝ :=
  max (vertexBalance tail head lower v.1) 0

/-- The capacity from a supported vertex to the new sink is the positive part of the negated
vertex balance of the lower bounds. -/
@[expose]
def sinkCapacity (tail head : A → V) (lower : A → ℝ)
    (v : SupportVertex tail head) : ℝ :=
  max (-vertexBalance tail head lower v.1) 0

/-- The capacity of an original arc is its upper bound minus its lower bound. The added terminal
arcs have the positive and negative parts of the lower-bound vertex balance. -/
@[expose]
def capacity (tail head : A → V) (lower upper : A → ℝ) :
    Arc tail head → ℝ
  | Sum.inl a => upper a - lower a
  | Sum.inr (Sum.inl v) => sourceCapacity tail head lower v
  | Sum.inr (Sum.inr v) => sinkCapacity tail head lower v

/-- The total capacity leaving the new source is the sum of source-arc capacities over all
supported vertices. -/
@[expose]
def totalSourceCapacity (tail head : A → V) (lower : A → ℝ) : ℝ :=
  Finset.sum (incidentVertexSupport tail head).attach (sourceCapacity tail head lower)

/-- The supported original vertices whose auxiliary nodes lie on the cut side. -/
@[expose]
def cutVertices
    (tail head : A → V) (S : Set (Vertex V)) : Finset V :=
  let _ : DecidablePred fun v : V ↦ Vertex.node v ∈ S := Classical.decPred _
  (incidentVertexSupport tail head).filter fun v ↦ Vertex.node v ∈ S

/-- The supported vertices outside the cut side, indexing the crossing source arcs. -/
@[expose]
def sourceArcCutVertices
    (tail head : A → V) (S : Set (Vertex V)) : Finset (SupportVertex tail head) :=
  let _ : DecidablePred fun v : SupportVertex tail head ↦ Vertex.node v.1 ∉ S :=
    Classical.decPred _
  (incidentVertexSupport tail head).attach.filter fun v ↦ Vertex.node v.1 ∉ S

/-- The supported vertices inside the cut side, indexing the crossing sink arcs. -/
@[expose]
def sinkArcCutVertices
    (tail head : A → V) (S : Set (Vertex V)) : Finset (SupportVertex tail head) :=
  let _ : DecidablePred fun v : SupportVertex tail head ↦ Vertex.node v.1 ∈ S :=
    Classical.decPred _
  (incidentVertexSupport tail head).attach.filter fun v ↦ Vertex.node v.1 ∈ S

/-- At a supported vertex, source capacity minus sink capacity equals the lower-bound imbalance. -/
theorem sourceCapacity_sub_sinkCapacity
    (tail head : A → V) (lower : A → ℝ) (v : SupportVertex tail head) :
    sourceCapacity tail head lower v - sinkCapacity tail head lower v =
      vertexBalance tail head lower v.1 := by
  by_cases h : 0 ≤ vertexBalance tail head lower v.1
  · have hneg : -vertexBalance tail head lower v.1 ≤ 0 := by
      linarith
    simp [sourceCapacity, sinkCapacity, h, hneg]
  · have hlt : vertexBalance tail head lower v.1 < 0 := lt_of_not_ge h
    have hle : vertexBalance tail head lower v.1 ≤ 0 := le_of_lt hlt
    have hpos : 0 ≤ -vertexBalance tail head lower v.1 := by
      linarith
    simp [sourceCapacity, sinkCapacity, hle, hpos]

/-- At a supported node, auxiliary inflow is original inflow plus the flow on its source arc. -/
theorem incoming_node
    (tail head : A → V) (f : Arc tail head → ℝ) (v : V)
    (hv : v ∈ incidentVertexSupport tail head) :
    NetworkFlow.incoming (LowerBound.head tail head) f (Vertex.node v) =
      NetworkFlow.incoming head (fun a ↦ f (originalArc a)) v + f (sourceArc ⟨v, hv⟩) := by
  classical
  -- Split the auxiliary arc type; only original arcs and the unique source arc enter `node v`.
  simpa [incoming_def, incomingArcs, Finset.sum_filter, Fintype.sum_sum_type, LowerBound.head,
    originalArc, sourceArc, eq_comm] using
    (sumIteSubtypeValue (incidentVertexSupport tail head) v hv
      (fun w ↦ f (sourceArc w))).symm

/-- At a supported node, auxiliary outflow is original outflow plus the flow on its sink arc. -/
theorem outgoing_node
    (tail head : A → V) (f : Arc tail head → ℝ) (v : V)
    (hv : v ∈ incidentVertexSupport tail head) :
    NetworkFlow.outgoing (LowerBound.tail tail head) f (Vertex.node v) =
      NetworkFlow.outgoing tail (fun a ↦ f (originalArc a)) v + f (sinkArc ⟨v, hv⟩) := by
  classical
  -- Split the auxiliary arc type; only original arcs and the unique sink arc leave `node v`.
  simpa [outgoing_def, outgoingArcs, Finset.sum_filter, Fintype.sum_sum_type, LowerBound.tail,
    originalArc, sinkArc, eq_comm] using
    (sumIteSubtypeValue (incidentVertexSupport tail head) v hv
      (fun w ↦ f (sinkArc w))).symm

/-- The capacity of an auxiliary source–sink cut sums the outgoing residual capacity on the
induced original cut and the capacities of the crossing source and sink arcs. -/
theorem cutCapacity_eq
    (tail head : A → V) (lower upper : A → ℝ) (S : Set (Vertex V))
    (hS : IsSTCutSide (Vertex.source) (Vertex.sink) S) :
    cutCapacity (LowerBound.tail tail head) (LowerBound.head tail head)
        (capacity tail head lower upper) S =
      Finset.sum (outgoingCutArcs tail head (cutVertices tail head S))
          (fun a ↦ upper a - lower a) +
        Finset.sum (sourceArcCutVertices tail head S) (sourceCapacity tail head lower) +
        Finset.sum (sinkArcCutVertices tail head S) (sinkCapacity tail head lower) := by
  classical
  rcases hS with ⟨hsource, hsink⟩
  have hOriginalSplit :
      (∑ a, if Vertex.node (tail a) ∈ S then
          if Vertex.node (head a) ∈ S then 0 else upper a - lower a else 0) =
        (∑ a, if Vertex.node (tail a) ∈ S then
            if Vertex.node (head a) ∈ S then 0 else upper a else 0) -
          ∑ a, if Vertex.node (tail a) ∈ S then
            if Vertex.node (head a) ∈ S then 0 else lower a else 0 := by
    -- Distribute subtraction only within the original-arc branch.
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro a ha
    by_cases htail : Vertex.node (tail a) ∈ S
    · by_cases hhead : Vertex.node (head a) ∈ S
      · simp [htail, hhead]
      · simp [htail, hhead]
    · simp [htail]
  have hCutSum (weight : A → ℝ) :
      (∑ a, if Vertex.node (tail a) ∈ S then
          if Vertex.node (head a) ∈ S then 0 else weight a else 0) =
        Finset.sum (outgoingCutArcs tail head (cutVertices tail head S)) weight := by
    -- Membership in the induced cut is equivalent to membership of each supported endpoint.
    rw [outgoingCutArcs, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro a ha
    simp [cutVertices, tail_mem_incidentVertexSupport tail head,
      head_mem_incidentVertexSupport tail head]
  have hOriginalContribution :
      (∑ a, if Vertex.node (tail a) ∈ S then
          if Vertex.node (head a) ∈ S then 0 else upper a - lower a else 0) =
        Finset.sum (outgoingCutArcs tail head (cutVertices tail head S))
          (fun a ↦ upper a - lower a) := by
    -- Original auxiliary arcs cross precisely when their endpoints cross the induced vertex cut.
    calc
      _ = (∑ a, if Vertex.node (tail a) ∈ S then
            if Vertex.node (head a) ∈ S then 0 else upper a else 0) -
          ∑ a, if Vertex.node (tail a) ∈ S then
            if Vertex.node (head a) ∈ S then 0 else lower a else 0 := hOriginalSplit
      _ = Finset.sum (outgoingCutArcs tail head (cutVertices tail head S)) upper -
          Finset.sum (outgoingCutArcs tail head (cutVertices tail head S)) lower := by
        exact congrArg₂ (fun x y : ℝ ↦ x - y) (hCutSum upper) (hCutSum lower)
      _ = _ := (Finset.sum_sub_distrib upper lower).symm
  have hSourceContribution :
      (∑ v ∈ (incidentVertexSupport tail head).attach,
          if Vertex.node v.1 ∈ S then 0 else sourceCapacity tail head lower v) =
        Finset.sum (sourceArcCutVertices tail head S) (sourceCapacity tail head lower) := by
    -- The source arcs crossing the cut are exactly those whose supported vertex lies outside it.
    rw [sourceArcCutVertices, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro v hv
    by_cases hnode : Vertex.node v.1 ∈ S
    · simp [hnode]
    · simp [hnode]
  have hSinkContribution :
      (∑ v ∈ (incidentVertexSupport tail head).attach,
          if Vertex.node v.1 ∈ S then sinkCapacity tail head lower v else 0) =
        Finset.sum (sinkArcCutVertices tail head S) (sinkCapacity tail head lower) := by
    -- The sink arcs crossing the cut are exactly those whose supported vertex lies inside it.
    rw [sinkArcCutVertices, Finset.sum_filter]
  -- Split the auxiliary arc type and rewrite the three resulting contributions separately.
  calc
    cutCapacity (LowerBound.tail tail head) (LowerBound.head tail head)
        (capacity tail head lower upper) S =
        (∑ a, if Vertex.node (tail a) ∈ S then
            if Vertex.node (head a) ∈ S then 0 else upper a - lower a else 0) +
          ((∑ v ∈ (incidentVertexSupport tail head).attach,
              if Vertex.node v.1 ∈ S then 0 else sourceCapacity tail head lower v) +
            ∑ v ∈ (incidentVertexSupport tail head).attach,
              if Vertex.node v.1 ∈ S then sinkCapacity tail head lower v else 0) := by
      rw [cutCapacity, outgoingCutArcs, Finset.sum_filter, Finset.sum_filter]
      simp [Fintype.sum_sum_type, LowerBound.tail, LowerBound.head, capacity, hsource, hsink,
        ite_not]
      refine congrArg₂ (fun x y : ℝ ↦ x + y) ?_ ?_
      · refine Finset.sum_congr rfl ?_
        intro a ha
        by_cases hnode : Vertex.node (head a) ∈ S <;> simp [hnode]
      · refine congrArg₂ (fun x y : ℝ ↦ x + y) ?_ rfl
        refine Finset.sum_congr rfl ?_
        intro v hv
        by_cases hnode : Vertex.node v.1 ∈ S <;> simp [hnode]
    _ = Finset.sum (outgoingCutArcs tail head (cutVertices tail head S))
          (fun a ↦ upper a - lower a) +
        Finset.sum (sourceArcCutVertices tail head S) (sourceCapacity tail head lower) +
        Finset.sum (sinkArcCutVertices tail head S) (sinkCapacity tail head lower) := by
      rw [hOriginalContribution, hSourceContribution, hSinkContribution]
      exact (add_assoc _ _ _).symm

/-- On supported vertices inside a cut, the sum of source-minus-sink capacities equals the
total lower-bound balance on the induced original side. -/
private lemma sinkSideCapacityDifferenceEqCutImbalance
    (tail head : A → V) (lower : A → ℝ) (S : Set (Vertex V)) :
    Finset.sum (sinkArcCutVertices tail head S)
        (fun v ↦ sourceCapacity tail head lower v - sinkCapacity tail head lower v) =
      Finset.sum (cutVertices tail head S)
        (vertexBalance tail head lower) := by
  classical
  calc
    Finset.sum (sinkArcCutVertices tail head S)
        (fun v ↦ sourceCapacity tail head lower v - sinkCapacity tail head lower v) =
        Finset.sum (sinkArcCutVertices tail head S)
          (fun v ↦ vertexBalance tail head lower v.1) := by
            -- Replace each capacity difference by its vertex imbalance.
            refine Finset.sum_congr rfl ?_
            intro v hv
            exact sourceCapacity_sub_sinkCapacity tail head lower v
    _ = Finset.sum (incidentVertexSupport tail head).attach
          (fun v ↦ if Vertex.node v.1 ∈ S then
            vertexBalance tail head lower v.1 else 0) := by
            rw [sinkArcCutVertices, Finset.sum_filter]
    _ = Finset.sum (incidentVertexSupport tail head)
          (fun v ↦ if Vertex.node v ∈ S then
            vertexBalance tail head lower v else 0) := by
            exact Finset.sum_attach (incidentVertexSupport tail head)
              (fun v ↦ if Vertex.node v ∈ S then
                vertexBalance tail head lower v else 0)
    _ = Finset.sum (cutVertices tail head S)
          (vertexBalance tail head lower) := by
            rw [cutVertices, Finset.sum_filter]

/-- Total source capacity is the sum of its contributions outside and inside an auxiliary cut. -/
private lemma totalSourceCapacityEqCutPartition
    (tail head : A → V) (lower : A → ℝ) (S : Set (Vertex V)) :
    totalSourceCapacity tail head lower =
      Finset.sum (sourceArcCutVertices tail head S) (sourceCapacity tail head lower) +
        Finset.sum (sinkArcCutVertices tail head S) (sourceCapacity tail head lower) := by
  classical
  have hSourceFinset :
      (incidentVertexSupport tail head).attach.filter
          (fun v ↦ Vertex.node v.1 ∉ S) = sourceArcCutVertices tail head S := by
    -- Identify the outside filter independently of its generated decidability proof.
    ext v
    simp [sourceArcCutVertices]
  have hSinkFinset :
      (incidentVertexSupport tail head).attach.filter
          (fun v ↦ Vertex.node v.1 ∈ S) = sinkArcCutVertices tail head S := by
    -- Identify the inside filter independently of its generated decidability proof.
    ext v
    simp [sinkArcCutVertices]
  -- Partition supported vertices by cut membership, then put the outside contribution first.
  calc
    totalSourceCapacity tail head lower =
        Finset.sum ((incidentVertexSupport tail head).attach.filter
            (fun v ↦ Vertex.node v.1 ∈ S)) (sourceCapacity tail head lower) +
          Finset.sum ((incidentVertexSupport tail head).attach.filter
            (fun v ↦ Vertex.node v.1 ∉ S)) (sourceCapacity tail head lower) := by
              exact (Finset.sum_filter_add_sum_filter_not
                (s := (incidentVertexSupport tail head).attach)
                (p := fun v : SupportVertex tail head ↦ Vertex.node v.1 ∈ S)
                (f := sourceCapacity tail head lower)).symm
    _ = Finset.sum (sinkArcCutVertices tail head S) (sourceCapacity tail head lower) +
          Finset.sum (sourceArcCutVertices tail head S) (sourceCapacity tail head lower) := by
            rw [hSinkFinset, hSourceFinset]
    _ = Finset.sum (sourceArcCutVertices tail head S) (sourceCapacity tail head lower) +
          Finset.sum (sinkArcCutVertices tail head S) (sourceCapacity tail head lower) := by
            exact add_comm _ _

/-- Every auxiliary source–sink cut has capacity at least the total source capacity if the
incoming lower bounds sum to at most the outgoing upper bounds on every original cut. -/
theorem totalSourceCapacity_le_cutCapacity
    (tail head : A → V) (lower upper : A → ℝ)
    (hcut :
      ∀ X : Set V, Finset.sum (incomingCutArcs tail head X) lower ≤
        Finset.sum (outgoingCutArcs tail head X) upper)
    (S : Set (Vertex V))
    (hS : IsSTCutSide (Vertex.source) (Vertex.sink) S) :
    totalSourceCapacity tail head lower ≤
      cutCapacity (LowerBound.tail tail head) (LowerBound.head tail head)
        (capacity tail head lower upper) S := by
  classical
  have hImbalance :
      Finset.sum (cutVertices tail head S)
          (vertexBalance tail head lower) ≤
        Finset.sum (outgoingCutArcs tail head (cutVertices tail head S))
          (fun a ↦ upper a - lower a) := by
    -- The original cut hypothesis bounds imbalance by outgoing residual capacity.
    rw [sum_vertexBalance_eq_cut_difference, Finset.sum_sub_distrib]
    exact sub_le_sub_right
      (hcut (cutVertices tail head S : Set V))
      (Finset.sum (outgoingCutArcs tail head (cutVertices tail head S)) lower)
  have hInside :
      Finset.sum (sinkArcCutVertices tail head S) (sourceCapacity tail head lower) -
          Finset.sum (sinkArcCutVertices tail head S) (sinkCapacity tail head lower) ≤
        Finset.sum (outgoingCutArcs tail head (cutVertices tail head S))
          (fun a ↦ upper a - lower a) := by
    -- Normalize the inside source-minus-sink sum to the preceding imbalance bound.
    rw [← Finset.sum_sub_distrib, sinkSideCapacityDifferenceEqCutImbalance]
    exact hImbalance
  -- Substitute the cut decomposition and finish the scalar inequality.
  rw [cutCapacity_eq tail head lower upper S hS,
    totalSourceCapacityEqCutPartition]
  linarith

/-- The total capacity entering the new sink is the sum of the sink-arc capacities
over all supported vertices. -/
@[expose]
def totalSinkCapacity (tail head : A → V) (lower : A → ℝ) : ℝ :=
  Finset.sum (incidentVertexSupport tail head).attach (sinkCapacity tail head lower)

/-- The auxiliary cut side consisting of the new source and all supported original nodes. -/
@[expose]
def fullSourceSide (tail head : A → V) : Set (Vertex V) :=
  {Vertex.source} ∪ Set.range fun v : SupportVertex tail head ↦ Vertex.node v.1

private lemma incomingCutArcs_incidentVertexSupport_eq_empty (tail head : A → V) :
    incomingCutArcs tail head (incidentVertexSupport tail head) = ∅ := by
  ext a
  simp [tail_mem_incidentVertexSupport tail head a]

private lemma outgoingCutArcs_incidentVertexSupport_eq_empty (tail head : A → V) :
    outgoingCutArcs tail head (incidentVertexSupport tail head) = ∅ := by
  ext a
  simp [head_mem_incidentVertexSupport tail head a]

/-- The total capacities of the added source and sink arcs agree for any lower-bound vector. -/
theorem totalSourceCapacity_eq_totalSinkCapacity (tail head : A → V) (lower : A → ℝ) :
    totalSourceCapacity tail head lower = totalSinkCapacity tail head lower := by
  apply sub_eq_zero.mp
  unfold totalSourceCapacity totalSinkCapacity
  rw [← Finset.sum_sub_distrib]
  simp only [sourceCapacity_sub_sinkCapacity]
  rw [Finset.sum_attach _ (vertexBalance tail head lower), sum_vertexBalance_eq_cut_difference,
    incomingCutArcs_incidentVertexSupport_eq_empty, outgoingCutArcs_incidentVertexSupport_eq_empty]
  simp

/-- The singleton consisting of the auxiliary source is a source–sink cut side. -/
theorem isSTCutSide_sourceSingleton :
    IsSTCutSide Vertex.source Vertex.sink ({Vertex.source} : Set (Vertex V)) := by
  simp [IsSTCutSide]

/-- The auxiliary source together with all supported original nodes forms a source–sink cut side. -/
theorem isSTCutSide_fullSourceSide (tail head : A → V) :
    IsSTCutSide Vertex.source Vertex.sink (fullSourceSide tail head) := by
  simp [IsSTCutSide, fullSourceSide]

/-- The capacity of the singleton source cut is the total capacity of the added source arcs. -/
theorem cutCapacity_sourceSingleton (tail head : A → V) (lower upper : A → ℝ) :
    cutCapacity (LowerBound.tail tail head) (LowerBound.head tail head)
        (capacity tail head lower upper) ({Vertex.source} : Set (Vertex V)) =
      totalSourceCapacity tail head lower := by
  classical
  rw [cutCapacity_eq tail head lower upper _ isSTCutSide_sourceSingleton]
  have hcut : cutVertices tail head ({Vertex.source} : Set (Vertex V)) = ∅ := by
    ext v
    simp [cutVertices]
  rw [hcut]
  have hout : outgoingCutArcs tail head (↑(∅ : Finset V) : Set V) = ∅ := by
    ext a
    simp
  rw [hout]
  simp [sourceArcCutVertices, sinkArcCutVertices, totalSourceCapacity]

/-- The cut containing the auxiliary source and all supported original nodes has capacity equal
to the total capacity of the added sink arcs. -/
theorem cutCapacity_fullSourceSide (tail head : A → V) (lower upper : A → ℝ) :
    cutCapacity (LowerBound.tail tail head) (LowerBound.head tail head)
        (capacity tail head lower upper) (fullSourceSide tail head) =
      totalSinkCapacity tail head lower := by
  classical
  -- Only sink arcs leave the side containing the source and all supported nodes.
  have hnode (v : SupportVertex tail head) : Vertex.node v.1 ∈ fullSourceSide tail head :=
    Or.inr ⟨v, rfl⟩
  have hcut : cutVertices tail head (fullSourceSide tail head) =
      incidentVertexSupport tail head := by
    ext v
    simp only [cutVertices, Finset.mem_filter, and_iff_left_iff_imp]
    intro hv
    exact hnode ⟨v, hv⟩
  rw [cutCapacity_eq tail head lower upper _ (isSTCutSide_fullSourceSide tail head), hcut,
    outgoingCutArcs_incidentVertexSupport_eq_empty]
  simp [sourceArcCutVertices, sinkArcCutVertices, totalSinkCapacity, hnode]

/-- If each lower bound is at most its upper bound, all auxiliary capacities are nonnegative. -/
theorem capacity_nonneg (tail head : A → V) (lower upper : A → ℝ)
    (hle : ∀ a, lower a ≤ upper a) :
    ∀ e : Arc tail head, 0 ≤ capacity tail head lower upper e
  | Sum.inl a => sub_nonneg.mpr (hle a)
  | Sum.inr (Sum.inl v) => by simp [capacity, sourceCapacity]
  | Sum.inr (Sum.inr v) => by simp [capacity, sinkCapacity]

end NetworkFlow.LowerBound
