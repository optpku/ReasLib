/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.NetworkFlow.ResidualPath
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shortest augmenting paths

A shortest augmenting-path step augments a feasible flow by the bottleneck capacity
of a residual source-to-sink path having the fewest arcs. The residual distances
from the source and to the sink cannot decrease under this step.

The source-to-sink distance and the number of original arcs on shortest residual
paths give a strictly increasing integer rank. A terminating execution on a
finite digraph makes at most `Fintype.card V * Fintype.card A` augmentations.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 4.3.3.
-/

public section

namespace NetworkFlow

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq A]

/-- A single shortest-augmenting-path step replaces a feasible flow `x` by the flow obtained by
augmenting it along a shortest residual `s,t`-path by its bottleneck value. -/
@[expose]
def IsShortestAugmentingPathStep
    (tail head : A → V) (s t : V) (c : A → ℝ) (x x' : A → ℝ) : Prop :=
  IsFeasibleSTFlow tail head s t c x ∧
    IsFeasibleSTFlow tail head s t c x' ∧
    ∃ ε : ℝ,
      ∃ P : List (ResidualArc A),
        IsShortestResidualSTPath tail head c x s t P ∧
        (∀ a ∈ P, ε ≤ residual_arc_capacity c x a) ∧
        (∃ a ∈ P, residual_arc_capacity c x a = ε) ∧
        x' = augment_flow x ε P

/-- A terminating shortest-augmenting-path execution starts from the zero flow, each consecutive
pair of flows is related by a shortest-augmenting-path step, and the last flow has no residual
`s,t`-path. -/
@[expose]
def IsTerminatingShortestAugmentingPathExecution
    (tail head : A → V) (s t : V) (c : A → ℝ) (xs : List (A → ℝ)) : Prop :=
  xs.head? = some (fun _ ↦ (0 : ℝ)) ∧
    xs.IsChain (IsShortestAugmentingPathStep tail head s t c) ∧
    ∀ x : A → ℝ,
      xs.getLast? = some x →
        NoResidualSTPath tail head c x s t

/-- A residual arc is relevant when it lies on a shortest residual
`s,t`-route in the residual graph. -/
private noncomputable def IsRelevantResidualArc
    (tail head : A → V) (c : A → ℝ) (s t : V) (x : A → ℝ) (a : ResidualArc A) : Prop :=
  IsActiveResidualArc c x a ∧
    residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 +
        residualDistance tail head c x (ResidualArc.head tail head a) t =
      residualDistance tail head c x s t

/-- The relevance count is taken on original arcs, so either residual
orientation of an edge contributes to the same ambient bound `|A|`. -/
private noncomputable def relevant_edge_count
    (tail head : A → V) (c : A → ℝ) (s t : V) (x : A → ℝ) : ℕ :=
  let _ : DecidablePred
      (fun e : A ↦ ∃ o : ResidualArcOrientation,
        IsRelevantResidualArc tail head c s t x ⟨e, o⟩) :=
    Classical.decPred _
  Fintype.card {e : A // ∃ o : ResidualArcOrientation,
    IsRelevantResidualArc tail head c s t x ⟨e, o⟩}

section

omit [DecidableEq A] in
/-- Counting relevant original arcs can never exceed the total number
of original arcs. -/
private lemma relevant_edge_count_le_card_edges
    (tail head : A → V) (c : A → ℝ) (s t : V) (x : A → ℝ) :
    relevant_edge_count tail head c s t x ≤ Fintype.card A := by
  classical
  -- The relevance count is a subtype cardinality inside the finite edge type.
  dsimp [relevant_edge_count]
  simpa using
    (Fintype.card_subtype_le
      (fun e : A ↦ ∃ o : ResidualArcOrientation,
        IsRelevantResidualArc tail head c s t x ⟨e, o⟩))

end

/-- The rank uses the residual `s,t`-distance as the
primary coordinate and the complement of the relevant-edge count as the tie-breaker. When there
is no residual `s,t`-path left, the rank takes its terminal value `|V| |A|`. -/
private noncomputable def sap_rank
    (tail head : A → V) (c : A → ℝ) (s t : V) (x : A → ℝ) : ℕ :=
  let _ : Decidable (∃ P : List (ResidualArc A), IsResidualSTPath tail head c x s t P) :=
    Classical.propDecidable _
  if _h : ∃ P : List (ResidualArc A), IsResidualSTPath tail head c x s t P then
    residualDistance tail head c x s t * Fintype.card A +
      (Fintype.card A - relevant_edge_count tail head c s t x)
  else
    Fintype.card V * Fintype.card A

section

omit [DecidableEq A] in
/-- Once the residual digraph has no `s,t`-path, the rank is exactly
the terminal value `|V| |A|`. -/
private lemma sap_rank_eq_bound_of_no_residual_path
    (tail head : A → V) (c : A → ℝ) (s t : V) (x : A → ℝ)
    (h : ¬ ∃ P : List (ResidualArc A), IsResidualSTPath tail head c x s t P) :
    sap_rank tail head c s t x = Fintype.card V * Fintype.card A := by
  -- The terminal branch of the rank definition is immediate from the missing-path hypothesis.
  classical
  simp [sap_rank, h]

end

/-- Every arc on a shortest residual `s,t`-path is relevant in the
rank decomposition. -/
private lemma memShortestResidualPathIsRelevant
    (tail head : A → V) (c : A → ℝ) {s t : V} (x : A → ℝ) (hst : s ≠ t)
    {P : List (ResidualArc A)} (hPshort : IsShortestResidualSTPath tail head c x s t P)
    {a : ResidualArc A} (ha : a ∈ P) :
    IsRelevantResidualArc tail head c s t x a := by
  -- The path membership gives activity, and the split-at-member identity gives the relevance
  -- equality used by `relevant_edge_count`.
  refine ⟨hPshort.1.2.1 a ha, ?_⟩
  exact shortestResidualPathMemberTotalEquality tail head c x hst hPshort ha

/-- A positive forward-use count recovers a concrete forward traversal
of the same original edge on the augmenting path. -/
private lemma existsForwardResidualUseOfCountPos
    {P : List (ResidualArc A)} {e : A}
    (hcount : 0 < residual_forward_use_count P e) :
    ∃ a ∈ P, a.edge = e ∧ a.orientation = .forward := by
  -- Convert the list count to the multiset positivity criterion to recover a path witness.
  have hcount' :
      0 < Multiset.countP (fun a : ResidualArc A ↦ a.edge = e ∧ a.orientation = .forward)
        (P : Multiset (ResidualArc A)) := by
    simpa [residual_forward_use_count] using hcount
  rcases Multiset.countP_pos.mp hcount' with ⟨a, haP, hae, haori⟩
  exact ⟨a, by simpa using haP, hae, haori⟩

/-- A positive backward-use count recovers a concrete backward traversal
of the same original edge on the augmenting path. -/
private lemma existsBackwardResidualUseOfCountPos
    {P : List (ResidualArc A)} {e : A}
    (hcount : 0 < residual_backward_use_count P e) :
    ∃ a ∈ P, a.edge = e ∧ a.orientation = .backward := by
  -- Convert the list count to the multiset positivity criterion to recover a path witness.
  have hcount' :
      0 < Multiset.countP (fun a : ResidualArc A ↦ a.edge = e ∧ a.orientation = .backward)
        (P : Multiset (ResidualArc A)) := by
    simpa [residual_backward_use_count] using hcount
  rcases Multiset.countP_pos.mp hcount' with ⟨a, haP, hae, haori⟩
  exact ⟨a, by simpa using haP, hae, haori⟩

omit [Fintype V] in
/-- If a residual arc is active after a shortest augmenting-path step
but was inactive before, then it is the reverse traversal of an original edge used on the chosen
shortest augmenting path. -/
private lemma newActiveResidualArcReversesPathArc
    (tail head : A → V) {s t : V} (c : A → ℝ) {x x' : A → ℝ}
    {a : ResidualArc A}
    (hstep : IsShortestAugmentingPathStep tail head s t c x x')
    (ha' : IsActiveResidualArc c x' a)
    (ha_old : ¬ IsActiveResidualArc c x a) :
    ∃ P : List (ResidualArc A),
      IsShortestResidualSTPath tail head c x s t P ∧
        ∃ b ∈ P,
          b.edge = a.edge ∧
            ResidualArc.tail tail head b = ResidualArc.head tail head a ∧
            ResidualArc.head tail head b = ResidualArc.tail tail head a := by
  rcases hstep with ⟨hx, hx', ε, P, hPshort, hε_le, hε_hit, rfl⟩
  have hε_pos : 0 < ε := by
    rcases hε_hit with ⟨b, hbP, hbcap⟩
    have hb_active : IsActiveResidualArc c x b := hPshort.1.2.1 b hbP
    rw [IsActiveResidualArc, hbcap] at hb_active
    exact hb_active
  refine ⟨P, hPshort, ?_⟩
  cases hori : a.orientation with
  | forward =>
      -- A newly active forward residual arc forces a net negative use-count gap, hence some
      -- backward traversal of the same original edge on the augmenting path.
      have hold_not : ¬ 0 < c a.edge - x a.edge := by
        simpa [IsActiveResidualArc, residual_arc_capacity, hori] using ha_old
      have hslack_nonneg : 0 ≤ c a.edge - x a.edge := sub_nonneg.mpr (hx.le_capacity a.edge)
      have hslack_zero : c a.edge - x a.edge = 0 := by
        linarith
      have hnew :
          0 <
            c a.edge -
              (x a.edge +
                ε * (((residual_forward_use_count P a.edge : ℕ) : ℝ) -
                  residual_backward_use_count P a.edge)) := by
        simpa [IsActiveResidualArc, residual_arc_capacity, augmentFlow_apply, hori] using ha'
      have hmul_neg :
          ε * (((residual_forward_use_count P a.edge : ℕ) : ℝ) -
              residual_backward_use_count P a.edge) < 0 := by
        linarith [hnew, hslack_zero]
      have hcount_gap :
          ((residual_forward_use_count P a.edge : ℕ) : ℝ) <
            residual_backward_use_count P a.edge := by
        have hdiff_neg :
            (((residual_forward_use_count P a.edge : ℕ) : ℝ) -
                residual_backward_use_count P a.edge) < 0 :=
          by nlinarith [hε_pos, hmul_neg]
        linarith
      have hbackward_ne_zero : residual_backward_use_count P a.edge ≠ 0 := by
        intro hzero
        have hzero_real :
            ((residual_backward_use_count P a.edge : ℕ) : ℝ) = 0 := by
          exact_mod_cast hzero
        have hforward_nonneg :
            0 ≤ ((residual_forward_use_count P a.edge : ℕ) : ℝ) := by
          positivity
        linarith
      have hbackward_pos : 0 < residual_backward_use_count P a.edge :=
        Nat.pos_of_ne_zero hbackward_ne_zero
      rcases existsBackwardResidualUseOfCountPos hbackward_pos with ⟨b, hbP, hbe, hbori⟩
      refine ⟨b, hbP, hbe, ?_, ?_⟩
      · simpa [ResidualArc.tail, ResidualArc.head, hori, hbori, hbe]
      · simpa [ResidualArc.tail, ResidualArc.head, hori, hbori, hbe]
  | backward =>
      -- A newly active backward residual arc forces a net positive use-count gap, hence some
      -- forward traversal of the same original edge on the augmenting path.
      have hold_not : ¬ 0 < x a.edge := by
        simpa [IsActiveResidualArc, residual_arc_capacity, hori] using ha_old
      have hflow_nonneg : 0 ≤ x a.edge := hx.nonneg a.edge
      have hflow_zero : x a.edge = 0 := by
        linarith
      have hnew :
          0 <
            x a.edge +
              ε * (((residual_forward_use_count P a.edge : ℕ) : ℝ) -
                residual_backward_use_count P a.edge) := by
        simpa [IsActiveResidualArc, residual_arc_capacity, augmentFlow_apply, hori] using ha'
      have hmul_pos :
          0 <
            ε * (((residual_forward_use_count P a.edge : ℕ) : ℝ) -
              residual_backward_use_count P a.edge) := by
        linarith [hnew, hflow_zero]
      have hcount_gap :
          ((residual_backward_use_count P a.edge : ℕ) : ℝ) <
            residual_forward_use_count P a.edge := by
        have hdiff_pos :
            0 <
              (((residual_forward_use_count P a.edge : ℕ) : ℝ) -
                residual_backward_use_count P a.edge) :=
          by nlinarith [hε_pos, hmul_pos]
        linarith
      have hforward_ne_zero : residual_forward_use_count P a.edge ≠ 0 := by
        intro hzero
        have hzero_real :
            ((residual_forward_use_count P a.edge : ℕ) : ℝ) = 0 := by
          exact_mod_cast hzero
        have hbackward_nonneg :
            0 ≤ ((residual_backward_use_count P a.edge : ℕ) : ℝ) := by
          positivity
        linarith
      have hforward_pos : 0 < residual_forward_use_count P a.edge :=
        Nat.pos_of_ne_zero hforward_ne_zero
      rcases existsForwardResidualUseOfCountPos hforward_pos with ⟨b, hbP, hbe, hbori⟩
      refine ⟨b, hbP, hbe, ?_, ?_⟩
      · simpa [ResidualArc.tail, ResidualArc.head, hori, hbori, hbe]
      · simpa [ResidualArc.tail, ResidualArc.head, hori, hbori, hbe]

/-- Every residual arc that is active after a shortest augmenting-path
step still satisfies the old source-distance triangle inequality in the pre-augmentation
residual graph. -/
private lemma oldLabelTriangleOfStepArc
    (tail head : A → V) {s t : V} (c : A → ℝ) {x x' : A → ℝ}
    (hstep : IsShortestAugmentingPathStep tail head s t c x x')
    (hst : s ≠ t) {a : ResidualArc A}
    (ha' : IsActiveResidualArc c x' a) :
    residualDistance tail head c x s (ResidualArc.head tail head a) ≤
        residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 := by
  by_cases ha_old : IsActiveResidualArc c x a
  · exact (residualDistanceTriangleOfActiveArc tail head c x s t ha_old).1
  · rcases newActiveResidualArcReversesPathArc tail head c hstep ha' ha_old with
      ⟨P, hPshort, b, hbP, _, hbtail, hbhead⟩
    have hb_labels :=
      shortestResidualPathMemberDistanceEqualities tail head c x hst hPshort hbP
    have hreverse :
        residualDistance tail head c x s (ResidualArc.tail tail head a) =
          residualDistance tail head c x s (ResidualArc.head tail head a) + 1 := by
      simpa [hbtail, hbhead] using hb_labels.1
    omega

/-- If the old source-distance to the start of a realized `x'`-path is
bounded by `n`, then the old source-distance to its end is bounded by `n` plus the path length. -/
private lemma oldSourceDistanceLeOfStepPath
    (tail head : A → V) {s t : V} (c : A → ℝ) {x x' : A → ℝ}
    (hstep : IsShortestAugmentingPathStep tail head s t c x x')
    (hst : s ≠ t) {u v : V} {n : ℕ} {P : List (ResidualArc A)}
    (hu : residualDistance tail head c x s u ≤ n)
    (hP : IsResidualPathBetween tail head c x' u v P) :
    residualDistance tail head c x s v ≤ n + P.length := by
  -- Induct along the realized `x'`-path while transporting each active arc back to an old
  -- source-label triangle inequality.
  induction P generalizing u n with
  | nil =>
      rcases hP with ⟨hPnil, huv⟩ | hPst
      · simpa [hPnil, huv] using hu
      · exact False.elim (hPst.1 rfl)
  | cons a P ih =>
      rcases hP with hnil | hPst
      · rcases hnil with ⟨hcons, _⟩
        simp at hcons
      · rcases hPst with ⟨_, hP_active, hP_head, hP_last, hP_chain⟩
        have ha_tail : ResidualArc.tail tail head a = u := by
          have htail_some : some (ResidualArc.tail tail head a) = some u := by
            simpa using hP_head
          exact Option.some.inj htail_some
        have ha_bound :
            residualDistance tail head c x s (ResidualArc.head tail head a) ≤ n + 1 := by
          -- Push the current old source-label bound across the first `x'`-active arc.
          calc
            residualDistance tail head c x s (ResidualArc.head tail head a)
                ≤ residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 :=
              oldLabelTriangleOfStepArc tail head c hstep hst (a := a)
                (hP_active a (by simp))
            _ = residualDistance tail head c x s u + 1 := by rw [ha_tail]
            _ ≤ n + 1 := Nat.add_le_add_right hu 1
        cases P with
        | nil =>
            have hv : v = ResidualArc.head tail head a := by
              have hhead_some : some (ResidualArc.head tail head a) = some v := by
                simpa using hP_last
              exact (Option.some.inj hhead_some).symm
            subst hv
            simpa using ha_bound
        | cons b Q =>
            have hchain' := hP_chain
            rw [List.isChain_cons_cons] at hchain'
            have hsuffix :
                IsResidualPathBetween tail head c x' (ResidualArc.head tail head a) v (b :: Q) := by
              refine Or.inr ?_
              refine ⟨by simp, ?_, ?_, ?_, hchain'.2⟩
              · intro z hz
                exact hP_active z (by simp [hz])
              · simpa [hchain'.1]
              · simpa using hP_last
            have hrec :=
              ih (u := ResidualArc.head tail head a) (n := n + 1) ha_bound hsuffix
            simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrec

/-- A shortest augmenting-path step cannot decrease any residual
distance measured from the fixed source `s`. -/
lemma residualSourceDistanceMonotoneOfShortestAugmentingStep
    (tail head : A → V) {s t : V} (c : A → ℝ) {x x' : A → ℝ}
    (hstep : IsShortestAugmentingPathStep tail head s t c x x')
    (hst : s ≠ t) (v : V) :
    residualDistance tail head c x s v ≤ residualDistance tail head c x' s v := by
  -- Realize a shortest generalized `x'`-path when one exists; otherwise `x'` already takes the
  -- default value `|V|`, which dominates every old residual distance.
  by_cases hpath : ∃ P : List (ResidualArc A), IsResidualPathBetween tail head c x' s v P
  · rcases existsPathBetweenRealizingResidualDistance tail head c x' hpath with
      ⟨P, hP, hP_len, _⟩
    have hs_self : residualDistance tail head c x s s ≤ 0 := by
      rw [residualDistanceSelf tail head c x s]
    have hbound :=
      oldSourceDistanceLeOfStepPath tail head c hstep hst (u := s) (n := 0) hs_self hP
    simpa [Nat.zero_add, hP_len] using hbound
  · rw [residualDistance_eq_card_of_no_path tail head c x' s v hpath]
    exact residualDistanceLeCardVertices tail head c x s v

/-- Every residual arc that is active after a shortest augmenting-path
step still satisfies the old sink-distance triangle inequality in the pre-augmentation
residual graph. -/
private lemma oldSinkTriangleOfStepArc
    (tail head : A → V) {s t : V} (c : A → ℝ) {x x' : A → ℝ}
    (hstep : IsShortestAugmentingPathStep tail head s t c x x')
    (hst : s ≠ t) {a : ResidualArc A}
    (ha' : IsActiveResidualArc c x' a) :
    residualDistance tail head c x (ResidualArc.tail tail head a) t ≤
      residualDistance tail head c x (ResidualArc.head tail head a) t + 1 := by
  by_cases ha_old : IsActiveResidualArc c x a
  · exact (residualDistanceTriangleOfActiveArc tail head c x s t ha_old).2
  · rcases newActiveResidualArcReversesPathArc tail head c hstep ha' ha_old with
      ⟨P, hPshort, b, hbP, _, hbtail, hbhead⟩
    have hb_labels :=
      shortestResidualPathMemberDistanceEqualities tail head c x hst hPshort hbP
    have hreverse :
        residualDistance tail head c x (ResidualArc.head tail head a) t =
          residualDistance tail head c x (ResidualArc.tail tail head a) t + 1 := by
      simpa [hbtail, hbhead] using hb_labels.2
    omega

/-- If the old sink-distance from the end of a realized `x'`-path is
bounded by `n`, then the old sink-distance from its start is bounded by the path length plus `n`.
-/
private lemma oldSinkDistanceLeOfStepPath
    (tail head : A → V) {s t : V} (c : A → ℝ) {x x' : A → ℝ}
    (hstep : IsShortestAugmentingPathStep tail head s t c x x')
    (hst : s ≠ t) {u v : V} {n : ℕ} {P : List (ResidualArc A)}
    (hv : residualDistance tail head c x v t ≤ n)
    (hP : IsResidualPathBetween tail head c x' u v P) :
    residualDistance tail head c x u t ≤ P.length + n := by
  -- Induct along the realized `x'`-path while transporting each active arc back to an old
  -- sink-label triangle inequality.
  induction P generalizing u n with
  | nil =>
      rcases hP with ⟨hPnil, huv⟩ | hPst
      · simpa [hPnil, huv] using hv
      · exact False.elim (hPst.1 rfl)
  | cons a P ih =>
      rcases hP with hnil | hPst
      · rcases hnil with ⟨hcons, _⟩
        simp at hcons
      · rcases hPst with ⟨_, hP_active, hP_head, hP_last, hP_chain⟩
        have ha_tail : ResidualArc.tail tail head a = u := by
          have htail_some : some (ResidualArc.tail tail head a) = some u := by
            simpa using hP_head
          exact Option.some.inj htail_some
        cases P with
        | nil =>
            have hv_eq : v = ResidualArc.head tail head a := by
              have hhead_some : some (ResidualArc.head tail head a) = some v := by
                simpa using hP_last
              exact (Option.some.inj hhead_some).symm
            subst hv_eq
            calc
              residualDistance tail head c x u t
                  = residualDistance tail head c x (ResidualArc.tail tail head a) t := by
                    rw [ha_tail]
              _ ≤ residualDistance tail head c x (ResidualArc.head tail head a) t + 1 :=
                oldSinkTriangleOfStepArc tail head c hstep hst
                  (a := a) (hP_active a (by simp))
              _ ≤ n + 1 := Nat.add_le_add_right hv 1
              _ = [a].length + n := by simp [Nat.add_comm]
        | cons b Q =>
            have hchain' := hP_chain
            rw [List.isChain_cons_cons] at hchain'
            have hsuffix :
                IsResidualPathBetween tail head c x' (ResidualArc.head tail head a) v (b :: Q) := by
              refine Or.inr ?_
              refine ⟨by simp, ?_, ?_, ?_, hchain'.2⟩
              · intro z hz
                exact hP_active z (by simp [hz])
              · simpa [hchain'.1]
              · simpa using hP_last
            have hrec :=
              ih (u := ResidualArc.head tail head a) (n := n) hv hsuffix
            calc
              residualDistance tail head c x u t
                  = residualDistance tail head c x (ResidualArc.tail tail head a) t := by
                    rw [ha_tail]
              _ ≤ residualDistance tail head c x (ResidualArc.head tail head a) t + 1 :=
                oldSinkTriangleOfStepArc tail head c hstep hst
                  (a := a) (hP_active a (by simp))
              _ ≤ (b :: Q).length + n + 1 := Nat.add_le_add_right hrec 1
              _ = (a :: b :: Q).length + n := by
                simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- A shortest augmenting-path step cannot decrease any residual
distance measured to the fixed sink `t`. -/
lemma residualSinkDistanceMonotoneOfShortestAugmentingStep
    (tail head : A → V) {s t : V} (c : A → ℝ) {x x' : A → ℝ}
    (hstep : IsShortestAugmentingPathStep tail head s t c x x')
    (hst : s ≠ t) (v : V) :
    residualDistance tail head c x v t ≤ residualDistance tail head c x' v t := by
  -- Realize a shortest generalized `x'`-path to the sink when one exists; otherwise `x'`
  -- already takes the default value `|V|`, which dominates every old residual distance.
  by_cases hpath : ∃ P : List (ResidualArc A), IsResidualPathBetween tail head c x' v t P
  · rcases existsPathBetweenRealizingResidualDistance tail head c x' hpath with
      ⟨P, hP, hP_len, _⟩
    have ht_self : residualDistance tail head c x t t ≤ 0 := by
      rw [residualDistanceSelf tail head c x t]
    have hbound :=
      oldSinkDistanceLeOfStepPath tail head c hstep hst
        (u := v) (v := t) (n := 0) ht_self hP
    simpa [Nat.add_comm, Nat.zero_add, hP_len] using hbound
  · rw [residualDistance_eq_card_of_no_path tail head c x' v t hpath]
    exact residualDistanceLeCardVertices tail head c x v t

/-- Under equal total residual distance, every `x'`-relevant oriented
residual arc is already relevant in the old residual graph with the same orientation. -/
private lemma relevantResidualArcOfEqualDistanceAfterStep
    (tail head : A → V) {s t : V} (c : A → ℝ) (hst : s ≠ t)
    {x x' : A → ℝ} {a : ResidualArc A}
    (hstep : IsShortestAugmentingPathStep tail head s t c x x')
    (hEq : residualDistance tail head c x' s t = residualDistance tail head c x s t)
    (ha : IsRelevantResidualArc tail head c s t x' a) :
    IsRelevantResidualArc tail head c s t x a := by
  rcases ha with ⟨ha_active, ha_total⟩
  have hsource_mon :
      residualDistance tail head c x s (ResidualArc.tail tail head a) ≤
        residualDistance tail head c x' s (ResidualArc.tail tail head a) :=
    residualSourceDistanceMonotoneOfShortestAugmentingStep tail head c hstep hst
      (ResidualArc.tail tail head a)
  have hsink_mon :
      residualDistance tail head c x (ResidualArc.head tail head a) t ≤
        residualDistance tail head c x' (ResidualArc.head tail head a) t :=
    residualSinkDistanceMonotoneOfShortestAugmentingStep tail head c hstep hst
      (ResidualArc.head tail head a)
  have hold_upper :
      residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 +
          residualDistance tail head c x (ResidualArc.head tail head a) t ≤
        residualDistance tail head c x s t := by
    -- Compare the old and new labels on the same oriented arc, then rewrite the new total
    -- distance back to the old one through the equal-distance hypothesis.
    calc
      residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 +
            residualDistance tail head c x (ResidualArc.head tail head a) t
          ≤
            residualDistance tail head c x' s (ResidualArc.tail tail head a) + 1 +
              residualDistance tail head c x (ResidualArc.head tail head a) t := by
        exact Nat.add_le_add_right (Nat.add_le_add_right hsource_mon 1) _
      _ ≤
            residualDistance tail head c x' s (ResidualArc.tail tail head a) + 1 +
              residualDistance tail head c x' (ResidualArc.head tail head a) t := by
        exact Nat.add_le_add_left hsink_mon _
      _ = residualDistance tail head c x' s t := ha_total
      _ = residualDistance tail head c x s t := hEq
  by_cases ha_old : IsActiveResidualArc c x a
  · have htriangle := residualDistanceTriangleOfActiveArc tail head c x s t ha_old
    have hold_lower :
        residualDistance tail head c x s t ≤
          residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 +
            residualDistance tail head c x (ResidualArc.head tail head a) t := by
      calc
        residualDistance tail head c x s t
            ≤
              residualDistance tail head c x s (ResidualArc.tail tail head a) +
                residualDistance tail head c x (ResidualArc.tail tail head a) t :=
          residualDistanceLeAddOfIntermediate tail head c x s
            (ResidualArc.tail tail head a) t
        _ ≤
              residualDistance tail head c x s (ResidualArc.tail tail head a) +
                (residualDistance tail head c x (ResidualArc.head tail head a) t + 1) := by
          exact Nat.add_le_add_left htriangle.2 _
        _ = residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 +
              residualDistance tail head c x (ResidualArc.head tail head a) t := by
          omega
    exact ⟨ha_old, Nat.le_antisymm hold_upper hold_lower⟩
  · rcases newActiveResidualArcReversesPathArc tail head c hstep ha_active ha_old with
      ⟨P, hPshort, b, hbP, _, hbtail, hbhead⟩
    have hb_total :=
      shortestResidualPathMemberTotalEquality tail head c x hst hPshort hbP
    have hb_labels :=
      shortestResidualPathMemberDistanceEqualities tail head c x hst hPshort hbP
    have hreverse_source :
        residualDistance tail head c x s (ResidualArc.tail tail head a) =
          residualDistance tail head c x s (ResidualArc.head tail head a) + 1 := by
      simpa [hbtail, hbhead] using hb_labels.1
    have hreverse_sink :
        residualDistance tail head c x (ResidualArc.head tail head a) t =
          residualDistance tail head c x (ResidualArc.tail tail head a) t + 1 := by
      simpa [hbtail, hbhead] using hb_labels.2
    have hreverse_total :
        residualDistance tail head c x s (ResidualArc.head tail head a) + 1 +
            residualDistance tail head c x (ResidualArc.tail tail head a) t =
          residualDistance tail head c x s t := by
      simpa [hbtail, hbhead] using hb_total
    -- A genuinely new `x'`-relevant arc would force an old route of length `d_x(s,t) + 2`,
    -- contradicting the transported upper bound from the equal-distance hypothesis.
    have : False := by
      omega
    exact False.elim this

/-- A shortest residual path cannot use the opposite residual
orientation of one of its member edges elsewhere on the same path. -/
private lemma oppositeResidualUseCountZeroOfShortestPathMember
    (tail head : A → V) (c x : A → ℝ) {s t : V} (hst : s ≠ t)
    {P : List (ResidualArc A)} (hPshort : IsShortestResidualSTPath tail head c x s t P)
    {a : ResidualArc A} (ha : a ∈ P) :
    match a.orientation with
    | .forward => residual_backward_use_count P a.edge = 0
    | .backward => residual_forward_use_count P a.edge = 0 := by
  -- Any opposite traversal of the same underlying edge would force contradictory source-label
  -- increments on the same shortest residual path.
  cases hori : a.orientation with
  | forward =>
      by_contra hcount
      have hcount_pos : 0 < residual_backward_use_count P a.edge := Nat.pos_of_ne_zero hcount
      rcases existsBackwardResidualUseOfCountPos hcount_pos with ⟨b, hbP, hbe, hbori⟩
      have ha_labels :=
        shortestResidualPathMemberDistanceEqualities tail head c x hst hPshort ha
      have hb_labels :=
        shortestResidualPathMemberDistanceEqualities tail head c x hst hPshort hbP
      have hb_reverse :
          residualDistance tail head c x s (ResidualArc.tail tail head a) =
            residualDistance tail head c x s (ResidualArc.head tail head a) + 1 := by
        simpa [ResidualArc.tail, ResidualArc.head, hori, hbe, hbori] using hb_labels.1
      omega
  | backward =>
      by_contra hcount
      have hcount_pos : 0 < residual_forward_use_count P a.edge := Nat.pos_of_ne_zero hcount
      rcases existsForwardResidualUseOfCountPos hcount_pos with ⟨b, hbP, hbe, hbori⟩
      have ha_labels :=
        shortestResidualPathMemberDistanceEqualities tail head c x hst hPshort ha
      have hb_labels :=
        shortestResidualPathMemberDistanceEqualities tail head c x hst hPshort hbP
      have hb_reverse :
          residualDistance tail head c x s (ResidualArc.tail tail head a) =
            residualDistance tail head c x s (ResidualArc.head tail head a) + 1 := by
        simpa [ResidualArc.tail, ResidualArc.head, hori, hbe, hbori] using hb_labels.1
      omega

/-- After augmenting by the bottleneck value, that bottleneck path arc
is no longer active in its original orientation. -/
private lemma bottleneckPathArcInactiveAfterAugment
    (tail head : A → V) (c x : A → ℝ) {s t : V} (hst : s ≠ t)
    {P : List (ResidualArc A)} (hPshort : IsShortestResidualSTPath tail head c x s t P)
    {ε : ℝ} {b : ResidualArc A}
    (hbP : b ∈ P)
    (hbcap : residual_arc_capacity c x b = ε) :
    ¬ IsActiveResidualArc c (augment_flow x ε P) b := by
  have hb_active : IsActiveResidualArc c x b := hPshort.1.2.1 b hbP
  have hε_pos : 0 < ε := by
    rw [← hbcap]
    exact hb_active
  cases hori : b.orientation with
  | forward =>
      have hbcap' : c b.edge - x b.edge = ε := by
        simpa [residual_arc_capacity, hori] using hbcap
      have hfwd_pos : 0 < residual_forward_use_count P b.edge := by
        have hcount :
            0 <
              Multiset.countP (fun a : ResidualArc A ↦ a.edge = b.edge ∧ a.orientation = .forward)
                (P : Multiset (ResidualArc A)) := by
          exact Multiset.countP_pos.mpr ⟨b, by simpa using hbP, rfl, hori⟩
        simpa [residual_forward_use_count] using hcount
      have hback_zero : residual_backward_use_count P b.edge = 0 := by
        simpa [hori] using
          oppositeResidualUseCountZeroOfShortestPathMember
            tail head c x hst hPshort hbP
      intro hb_new
      have hfwd_one : (1 : ℝ) ≤ ((residual_forward_use_count P b.edge : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hfwd_pos
      have hnew :
          0 < c b.edge - (x b.edge + ε * (((residual_forward_use_count P b.edge : ℕ) : ℝ))) := by
        simpa [IsActiveResidualArc, residual_arc_capacity, augmentFlow_apply, hori, hback_zero]
          using hb_new
      have hnonpos :
          c b.edge - (x b.edge + ε * (((residual_forward_use_count P b.edge : ℕ) : ℝ))) ≤ 0 := by
        nlinarith [hbcap', hε_pos, hfwd_one]
      exact (not_lt_of_ge hnonpos) hnew
  | backward =>
      have hbcap' : x b.edge = ε := by
        simpa [residual_arc_capacity, hori] using hbcap
      have hback_pos : 0 < residual_backward_use_count P b.edge := by
        have hcount :
            0 <
              Multiset.countP (fun a : ResidualArc A ↦ a.edge = b.edge ∧ a.orientation = .backward)
                (P : Multiset (ResidualArc A)) := by
          exact Multiset.countP_pos.mpr ⟨b, by simpa using hbP, rfl, hori⟩
        simpa [residual_backward_use_count] using hcount
      have hfwd_zero : residual_forward_use_count P b.edge = 0 := by
        simpa [hori] using
          oppositeResidualUseCountZeroOfShortestPathMember
            tail head c x hst hPshort hbP
      intro hb_new
      have hback_one : (1 : ℝ) ≤ ((residual_backward_use_count P b.edge : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hback_pos
      have hnew :
          0 < x b.edge - ε * (((residual_backward_use_count P b.edge : ℕ) : ℝ)) := by
        simpa [IsActiveResidualArc, residual_arc_capacity, augmentFlow_apply, hori, hfwd_zero]
          using hb_new
      have hnonpos :
          x b.edge - ε * (((residual_backward_use_count P b.edge : ℕ) : ℝ)) ≤ 0 := by
        nlinarith [hbcap', hε_pos, hback_one]
      exact (not_lt_of_ge hnonpos) hnew

/-- A relevant residual arc forces the source label to increase by one
along the arc and the sink label to decrease by one. -/
private lemma relevantResidualArcDistanceEqualities
    (tail head : A → V) (c : A → ℝ) (s t : V) (x : A → ℝ) {a : ResidualArc A}
    (ha : IsRelevantResidualArc tail head c s t x a) :
    residualDistance tail head c x s (ResidualArc.head tail head a) =
        residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 ∧
      residualDistance tail head c x (ResidualArc.tail tail head a) t =
        residualDistance tail head c x (ResidualArc.head tail head a) t + 1 := by
  rcases ha with ⟨ha_active, ha_total⟩
  have htriangle := residualDistanceTriangleOfActiveArc tail head c x s t ha_active
  have hsource_lower :
      residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 ≤
        residualDistance tail head c x s (ResidualArc.head tail head a) := by
    have hmid :
        residualDistance tail head c x s t ≤
          residualDistance tail head c x s (ResidualArc.head tail head a) +
            residualDistance tail head c x (ResidualArc.head tail head a) t :=
      residualDistanceLeAddOfIntermediate tail head c x s
        (ResidualArc.head tail head a) t
    rw [← ha_total] at hmid
    omega
  have hsink_lower :
      residualDistance tail head c x (ResidualArc.head tail head a) t + 1 ≤
        residualDistance tail head c x (ResidualArc.tail tail head a) t := by
    -- The same concatenation argument through the arc tail gives the reverse sink inequality.
    have hmid :
        residualDistance tail head c x s t ≤
          residualDistance tail head c x s (ResidualArc.tail tail head a) +
            residualDistance tail head c x (ResidualArc.tail tail head a) t :=
      residualDistanceLeAddOfIntermediate tail head c x s
        (ResidualArc.tail tail head a) t
    rw [← ha_total] at hmid
    omega
  exact ⟨Nat.le_antisymm htriangle.1 hsource_lower, Nat.le_antisymm htriangle.2 hsink_lower⟩

/-- One original edge cannot be relevant in both residual orientations
at the same time, because relevance forces contradictory source-label increments. -/
private lemma notBothOrientationsRelevantOnSameEdge
    (tail head : A → V) (c : A → ℝ) (s t : V) (x : A → ℝ) (e : A) :
    ¬ (IsRelevantResidualArc tail head c s t x ⟨e, .forward⟩ ∧
        IsRelevantResidualArc tail head c s t x ⟨e, .backward⟩) := by
  rintro ⟨hforward, hbackward⟩
  have hforward_eq :=
    relevantResidualArcDistanceEqualities tail head c s t x hforward
  have hforward_eq' :
      residualDistance tail head c x s (head e) =
        residualDistance tail head c x s (tail e) + 1 ∧
      residualDistance tail head c x (tail e) t =
        residualDistance tail head c x (head e) t + 1 := by
    simpa [ResidualArc.tail, ResidualArc.head] using hforward_eq
  have hforward_total :
      residualDistance tail head c x s (tail e) + 1 +
          residualDistance tail head c x (head e) t =
        residualDistance tail head c x s t := by
    simpa [ResidualArc.tail, ResidualArc.head] using hforward.2
  have hbackward_total :
      residualDistance tail head c x s (head e) + 1 +
          residualDistance tail head c x (tail e) t =
        residualDistance tail head c x s t := by
    simpa [ResidualArc.tail, ResidualArc.head] using hbackward.2
  -- After simplifying both orientations to the original tail/head maps, the backward relevance
  -- equality exceeds the forward one by two.
  have hforward_source := hforward_eq'.1
  have hforward_sink := hforward_eq'.2
  omega

omit [DecidableEq A] in
/-- If a residual `s,t`-path exists, then at least one original edge is
relevant for the rank tie-breaker. -/
private lemma relevantEdgeCountPosOfPath
    (tail head : A → V) (c : A → ℝ) {s t : V} (x : A → ℝ) (hst : s ≠ t)
    (hpath : ∃ P : List (ResidualArc A), IsResidualSTPath tail head c x s t P) :
    0 < relevant_edge_count tail head c s t x := by
  classical
  -- Choose a shortest realized residual path, take one of its arcs, and count its underlying
  -- original edge in the relevance subtype.
  rcases hpath with ⟨Q, hQ⟩
  have hQ_between :
      ∃ P : List (ResidualArc A), IsResidualPathBetween tail head c x s t P := by
    exact ⟨Q, (isResidualSTPath_iff_isResidualPathBetween tail head c x hst Q).1 hQ⟩
  rcases existsPathBetweenRealizingResidualDistance tail head c x hQ_between with
    ⟨P, hP_between, _, hP_short⟩
  have hP : IsResidualSTPath tail head c x s t P :=
    (isResidualSTPath_iff_isResidualPathBetween tail head c x hst P).2 hP_between
  have hPshort : IsShortestResidualSTPath tail head c x s t P := by
    refine ⟨hP, ?_⟩
    intro R hR
    exact hP_short R ((isResidualSTPath_iff_isResidualPathBetween tail head c x hst R).1 hR)
  rcases List.exists_mem_of_ne_nil (l := P) hP.1 with ⟨a, haP⟩
  have ha_rel :
      IsRelevantResidualArc tail head c s t x a :=
    memShortestResidualPathIsRelevant tail head c x hst hPshort haP
  change 0 < Fintype.card {e : A // ∃ o : ResidualArcOrientation,
    IsRelevantResidualArc tail head c s t x ⟨e, o⟩}
  refine Fintype.card_pos_iff.mpr ?_
  refine ⟨⟨a.edge, a.orientation, ?_⟩⟩
  simpa using ha_rel

section

omit [DecidableEq A] in
/-- The residual `s,t`-distance and relevance count together keep the
rank inside the interval `[0, |V| |A|]`. -/
private lemma sap_rank_le_bound
    (tail head : A → V) (c : A → ℝ) {s t : V} (hst : s ≠ t) (x : A → ℝ) :
    sap_rank tail head c s t x ≤ Fintype.card V * Fintype.card A := by
  -- Split by reachability: the terminal branch is exact, and the reachable branch is bounded by
  -- the shortest-path distance together with the ambient edge-count cap.
  classical
  by_cases hpath : ∃ P : List (ResidualArc A), IsResidualSTPath tail head c x s t P
  · have hpath_between :
        ∃ P : List (ResidualArc A), IsResidualPathBetween tail head c x s t P := by
      rcases hpath with ⟨P, hP⟩
      exact ⟨P, (isResidualSTPath_iff_isResidualPathBetween tail head c x hst P).1 hP⟩
    rcases existsPathBetweenRealizingResidualDistance tail head c x hpath_between with
      ⟨P, hP_between, hP_len, hP_shortest⟩
    have hdist_lt : residualDistance tail head c x s t < Fintype.card V := by
      rw [← hP_len]
      exact shortest_residual_path_length_lt_card_vertices
        tail head c x hst hP_between hP_shortest
    have hcount_le : relevant_edge_count tail head c s t x ≤ Fintype.card A :=
      relevant_edge_count_le_card_edges tail head c s t x
    have hsub_le : Fintype.card A - relevant_edge_count tail head c s t x ≤ Fintype.card A :=
      Nat.sub_le _ _
    have hdist_mul :
        residualDistance tail head c x s t * Fintype.card A + Fintype.card A ≤
          Fintype.card V * Fintype.card A := by
      have hsucc_le : residualDistance tail head c x s t + 1 ≤ Fintype.card V :=
        Nat.succ_le_of_lt hdist_lt
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right (Fintype.card A) hsucc_le
    have hsap :
        sap_rank tail head c s t x =
          residualDistance tail head c x s t * Fintype.card A +
            (Fintype.card A - relevant_edge_count tail head c s t x) := by
      simp [sap_rank, hpath]
    rw [hsap]
    calc
      residualDistance tail head c x s t * Fintype.card A +
            (Fintype.card A - relevant_edge_count tail head c s t x)
          ≤ residualDistance tail head c x s t * Fintype.card A + Fintype.card A := by
        exact Nat.add_le_add_left hsub_le _
      _ ≤ Fintype.card V * Fintype.card A := hdist_mul
  · rw [sap_rank_eq_bound_of_no_residual_path tail head c s t x hpath]

end

/-- If a residual `s,t`-path exists between distinct terminals, the rank is strictly below
its terminal value `|V| |A|`. -/
private lemma sap_rank_lt_bound_of_path
    (tail head : A → V) (c : A → ℝ) {s t : V} (hst : s ≠ t) (x : A → ℝ)
    (hpath : ∃ P : List (ResidualArc A), IsResidualSTPath tail head c x s t P) :
    sap_rank tail head c s t x < Fintype.card V * Fintype.card A := by
  -- The distance coordinate stays below `|V|`, and when a path exists the relevance tie-breaker
  -- is strictly smaller than `|A|` because at least one original edge is relevant.
  classical
  have hpath_between :
      ∃ P : List (ResidualArc A), IsResidualPathBetween tail head c x s t P := by
    rcases hpath with ⟨P, hP⟩
    exact ⟨P, (isResidualSTPath_iff_isResidualPathBetween tail head c x hst P).1 hP⟩
  rcases existsPathBetweenRealizingResidualDistance tail head c x hpath_between with
    ⟨P, hP_between, hP_len, hP_shortest⟩
  have hdist_lt : residualDistance tail head c x s t < Fintype.card V := by
    rw [← hP_len]
    exact shortest_residual_path_length_lt_card_vertices
      tail head c x hst hP_between hP_shortest
  have hcount_pos :
      0 < relevant_edge_count tail head c s t x :=
    relevantEdgeCountPosOfPath tail head c x hst hpath
  have hcount_le :
      relevant_edge_count tail head c s t x ≤ Fintype.card A :=
    relevant_edge_count_le_card_edges tail head c s t x
  have hcardA_pos : 0 < Fintype.card A :=
    lt_of_lt_of_le hcount_pos hcount_le
  have hsub_lt :
      Fintype.card A - relevant_edge_count tail head c s t x < Fintype.card A :=
    Nat.sub_lt hcardA_pos hcount_pos
  have hsap :
      sap_rank tail head c s t x =
        residualDistance tail head c x s t * Fintype.card A +
          (Fintype.card A - relevant_edge_count tail head c s t x) := by
    simp [sap_rank, hpath]
  rw [hsap]
  calc
    residualDistance tail head c x s t * Fintype.card A +
          (Fintype.card A - relevant_edge_count tail head c s t x)
        <
      residualDistance tail head c x s t * Fintype.card A + Fintype.card A := by
      exact Nat.add_lt_add_left hsub_lt _
    _ = (residualDistance tail head c x s t + 1) * Fintype.card A := by
      simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    _ ≤ Fintype.card V * Fintype.card A := by
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hdist_lt)

/-- When a shortest augmenting-path step leaves the `s,t` residual
distance unchanged, the original-edge relevance count must strictly drop. -/
private lemma relevantEdgeCountLtOfEqualDistanceAfterStep
    (tail head : A → V) {s t : V} (c : A → ℝ) (hst : s ≠ t)
    {x x' : A → ℝ}
    (hstep : IsShortestAugmentingPathStep tail head s t c x x')
    (hEq : residualDistance tail head c x' s t = residualDistance tail head c x s t) :
    relevant_edge_count tail head c s t x' <
      relevant_edge_count tail head c s t x := by
  classical
  rcases hstep with ⟨hx, hx', ε, P, hPshort, hε_le, hε_hit, rfl⟩
  let R : A → Prop := fun e ↦
    ∃ o : ResidualArcOrientation,
      IsRelevantResidualArc tail head c s t x ⟨e, o⟩
  let R' : A → Prop := fun e ↦
    ∃ o : ResidualArcOrientation,
      IsRelevantResidualArc tail head c s t (augment_flow x ε P) ⟨e, o⟩
  have hstep' : IsShortestAugmentingPathStep tail head s t c x (augment_flow x ε P) := by
    exact ⟨hx, hx', ε, P, hPshort, hε_le, hε_hit, rfl⟩
  have hsubset : ∀ e : A, R' e → R e := by
    intro e he
    rcases he with ⟨o, ho⟩
    exact ⟨o, relevantResidualArcOfEqualDistanceAfterStep
      tail head c hst hstep' hEq ho⟩
  rcases hε_hit with ⟨⟨e, bo⟩, hbP, hbcap⟩
  have hb_old_rel :
      IsRelevantResidualArc tail head c s t x ⟨e, bo⟩ :=
    memShortestResidualPathIsRelevant tail head c x hst hPshort hbP
  have hb_in_R : R e := ⟨bo, hb_old_rel⟩
  have hb_same_inactive :
      ¬ IsActiveResidualArc c (augment_flow x ε P) ⟨e, bo⟩ := by
    simpa using
      bottleneckPathArcInactiveAfterAugment
        tail head c x hst hPshort (b := ⟨e, bo⟩) hbP hbcap
  have hb_not_new : ¬ R' e := by
    intro hb_new
    rcases hb_new with ⟨o, ho⟩
    have hold :
        IsRelevantResidualArc tail head c s t x ⟨e, o⟩ :=
      relevantResidualArcOfEqualDistanceAfterStep tail head c hst hstep' hEq ho
    by_cases ho_same : o = bo
    · have hactive_same :
          IsActiveResidualArc c (augment_flow x ε P) ⟨e, bo⟩ := by
        simpa [ho_same] using ho.1
      exact hb_same_inactive hactive_same
    · cases bo with
      | forward =>
          cases o with
          | forward =>
              exact False.elim (ho_same rfl)
          | backward =>
              have hb_forward :
                  IsRelevantResidualArc tail head c s t x ⟨e, .forward⟩ := hb_old_rel
              exact
                (notBothOrientationsRelevantOnSameEdge tail head c s t x e)
                  ⟨hb_forward, hold⟩
      | backward =>
          cases o with
          | forward =>
              have hb_backward :
                  IsRelevantResidualArc tail head c s t x ⟨e, .backward⟩ := hb_old_rel
              exact
                (notBothOrientationsRelevantOnSameEdge tail head c s t x e)
                  ⟨hold, hb_backward⟩
          | backward =>
              exact False.elim (ho_same rfl)
  have hcard_lt :
      Fintype.card {e : A // R' e} < Fintype.card {e : A // R e} := by
    let f : {e : A // R' e} → {e : A // R e} := fun e ↦ ⟨e.1, hsubset e.1 e.2⟩
    have hf_inj : Function.Injective f := by
      intro e₁ e₂ h
      exact Subtype.ext (congrArg (fun z : {e : A // R e} => z.1) h)
    have hf_not_surj : ¬ Function.Surjective f := by
      intro hf_surj
      rcases hf_surj ⟨e, hb_in_R⟩ with ⟨e', heq⟩
      have hval : e'.1 = e := congrArg (fun z : {e : A // R e} => z.1) heq
      exact hb_not_new (hval ▸ e'.2)
    exact Fintype.card_lt_of_injective_not_surjective f hf_inj hf_not_surj
  simpa [relevant_edge_count, R, R'] using hcard_lt

/-- A shortest augmentation between distinct terminals strictly increases the rank.
When the residual distance stays fixed, the relevant original arc count strictly decreases. -/
private lemma sap_rank_strict_increase_of_step
    (tail head : A → V) {s t : V} (c : A → ℝ) (hst : s ≠ t)
    {x x' : A → ℝ}
    (hstep : IsShortestAugmentingPathStep tail head s t c x x') :
    sap_rank tail head c s t x < sap_rank tail head c s t x' := by
  classical
  rcases hstep with ⟨hx, hx', ε, P, hPshort, hε_le, hε_hit, rfl⟩
  have hstep' : IsShortestAugmentingPathStep tail head s t c x (augment_flow x ε P) := by
    exact ⟨hx, hx', ε, P, hPshort, hε_le, hε_hit, rfl⟩
  have hpath : ∃ Q : List (ResidualArc A), IsResidualSTPath tail head c x s t Q := ⟨P, hPshort.1⟩
  by_cases hpath' : ∃ Q : List (ResidualArc A),
      IsResidualSTPath tail head c (augment_flow x ε P) s t Q
  · have hdist_le :
        residualDistance tail head c x s t ≤
          residualDistance tail head c (augment_flow x ε P) s t :=
      residualSourceDistanceMonotoneOfShortestAugmentingStep tail head c hstep' hst t
    have hsap_old :
        sap_rank tail head c s t x =
          residualDistance tail head c x s t * Fintype.card A +
            (Fintype.card A - relevant_edge_count tail head c s t x) := by
      simp [sap_rank, hpath]
    have hsap_new :
        sap_rank tail head c s t (augment_flow x ε P) =
          residualDistance tail head c (augment_flow x ε P) s t * Fintype.card A +
            (Fintype.card A -
              relevant_edge_count tail head c s t (augment_flow x ε P)) := by
      simp [sap_rank, hpath']
    rw [hsap_old, hsap_new]
    by_cases hEq :
        residualDistance tail head c x s t =
          residualDistance tail head c (augment_flow x ε P) s t
    · have hcount_lt :
          relevant_edge_count tail head c s t (augment_flow x ε P) <
            relevant_edge_count tail head c s t x :=
        relevantEdgeCountLtOfEqualDistanceAfterStep tail head c hst hstep' hEq.symm
      have hcount_le_old :
          relevant_edge_count tail head c s t x ≤ Fintype.card A :=
        relevant_edge_count_le_card_edges tail head c s t x
      have hcount_le_new :
          relevant_edge_count tail head c s t (augment_flow x ε P) ≤ Fintype.card A :=
        relevant_edge_count_le_card_edges tail head c s t (augment_flow x ε P)
      have hsub_lt :
          Fintype.card A - relevant_edge_count tail head c s t x <
            Fintype.card A - relevant_edge_count tail head c s t (augment_flow x ε P) := by
        omega
      calc
        residualDistance tail head c x s t * Fintype.card A +
              (Fintype.card A - relevant_edge_count tail head c s t x)
            <
          residualDistance tail head c x s t * Fintype.card A +
            (Fintype.card A - relevant_edge_count tail head c s t (augment_flow x ε P)) := by
          exact Nat.add_lt_add_left hsub_lt _
        _ =
            residualDistance tail head c (augment_flow x ε P) s t * Fintype.card A +
              (Fintype.card A - relevant_edge_count tail head c s t (augment_flow x ε P)) := by
          rw [← hEq]
    · have hdist_lt :
          residualDistance tail head c x s t <
            residualDistance tail head c (augment_flow x ε P) s t := by
        exact lt_of_le_of_ne hdist_le hEq
      have hcount_pos :
          0 < relevant_edge_count tail head c s t x :=
        relevantEdgeCountPosOfPath tail head c x hst hpath
      have hcount_le :
          relevant_edge_count tail head c s t x ≤ Fintype.card A :=
        relevant_edge_count_le_card_edges tail head c s t x
      have hcardA_pos : 0 < Fintype.card A :=
        lt_of_lt_of_le hcount_pos hcount_le
      have hsub_lt :
          Fintype.card A - relevant_edge_count tail head c s t x < Fintype.card A :=
        Nat.sub_lt hcardA_pos hcount_pos
      calc
        residualDistance tail head c x s t * Fintype.card A +
              (Fintype.card A - relevant_edge_count tail head c s t x)
            <
          residualDistance tail head c x s t * Fintype.card A + Fintype.card A := by
          exact Nat.add_lt_add_left hsub_lt _
        _ = (residualDistance tail head c x s t + 1) * Fintype.card A := by
          simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        _ ≤ residualDistance tail head c (augment_flow x ε P) s t * Fintype.card A := by
          exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hdist_lt)
        _ ≤
            residualDistance tail head c (augment_flow x ε P) s t * Fintype.card A +
              (Fintype.card A -
                relevant_edge_count tail head c s t (augment_flow x ε P)) := by
          exact Nat.le_add_right _ _
  · rw [sap_rank_eq_bound_of_no_residual_path tail head c s t (augment_flow x ε P) hpath']
    exact sap_rank_lt_bound_of_path tail head c hst x hpath

/-- Given a finite digraph `D = (V, A)` encoded by its tail and head maps,
distinct nodes `s,t ∈ V`, and capacities `c_e` on the arcs, every terminating execution of the
shortest augmenting path algorithm uses at most `|V| |A|` augmentations. -/
theorem shortestAugmentingPath_iteration_bound
    (tail head : A → V) {s t : V} (hst : s ≠ t) (c : A → ℝ)
    {xs : List (A → ℝ)}
    (hxs : IsTerminatingShortestAugmentingPathExecution tail head s t c xs) :
    xs.length - 1 ≤ Fintype.card V * Fintype.card A := by
  classical
  let bound := Fintype.card V * Fintype.card A
  rcases hxs with ⟨_, hchain, _⟩
  let f : Fin xs.length → Fin (bound + 1) := fun i ↦
    ⟨sap_rank tail head c s t (xs.get i),
      Nat.lt_succ_of_le (sap_rank_le_bound tail head c hst (xs.get i))⟩
  have hRankChain : (xs.map (fun x ↦ sap_rank tail head c s t x)).IsChain (· < ·) := by
    -- Each shortest augmenting step strictly increases the rank.
    exact List.isChain_map_of_isChain
      (fun x ↦ sap_rank tail head c s t x)
      (fun x y hxy ↦ sap_rank_strict_increase_of_step tail head c hst hxy)
      hchain
  have hRankPairwise : (xs.map (fun x ↦ sap_rank tail head c s t x)).Pairwise (· < ·) := by
    -- A chain of strict inequalities is pairwise because `<` is transitive on `ℕ`.
    simpa using (List.isChain_iff_pairwise.mp hRankChain)
  have hf_injective : Function.Injective f := by
    intro i j hij
    -- Equal bounded ranks force equal stage indices because the ranks are strictly increasing.
    rcases lt_trichotomy i j with hij_lt | rfl | hij_gt
    · exfalso
      let i' : Fin (xs.map (fun x ↦ sap_rank tail head c s t x)).length := ⟨i.1, by simpa⟩
      let j' : Fin (xs.map (fun x ↦ sap_rank tail head c s t x)).length := ⟨j.1, by simpa⟩
      have hij_lt' : i' < j' := hij_lt
      have hltRanks :
          sap_rank tail head c s t (xs.get i) < sap_rank tail head c s t (xs.get j) := by
        simpa [i', j'] using hRankPairwise.rel_get_of_lt hij_lt'
      have hEqRanks :
          sap_rank tail head c s t (xs.get i) = sap_rank tail head c s t (xs.get j) := by
        simpa [f] using congrArg Fin.val hij
      exact (Nat.ne_of_lt hltRanks) hEqRanks
    · rfl
    · exfalso
      let i' : Fin (xs.map (fun x ↦ sap_rank tail head c s t x)).length := ⟨i.1, by simpa⟩
      let j' : Fin (xs.map (fun x ↦ sap_rank tail head c s t x)).length := ⟨j.1, by simpa⟩
      have hij_gt' : j' < i' := hij_gt
      have hltRanks :
          sap_rank tail head c s t (xs.get j) < sap_rank tail head c s t (xs.get i) := by
        simpa [i', j'] using hRankPairwise.rel_get_of_lt hij_gt'
      have hEqRanks :
          sap_rank tail head c s t (xs.get j) = sap_rank tail head c s t (xs.get i) := by
        simpa [f] using congrArg Fin.val hij.symm
      exact (Nat.ne_of_lt hltRanks) hEqRanks
  have hlen : xs.length ≤ bound + 1 := by
    -- The strictly increasing rank embeds all stages into `Fin (bound + 1)`.
    simpa [bound] using (Fintype.card_le_of_injective f hf_injective)
  -- Subtracting the initial zero-flow stage converts the stage bound into the augmentation bound.
  simpa [bound, Nat.pred_eq_sub_one] using Nat.pred_le_pred hlen

end NetworkFlow
