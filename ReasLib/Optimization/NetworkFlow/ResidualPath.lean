/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.NetworkFlow.Augmentation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Duplicate
public import Mathlib.Order.Lattice.Nat

/-!
# Paths and distances in residual networks

Generalized residual paths include the empty path from a vertex to itself.
On a finite vertex set, residual distance is the minimum length of such a path
and takes the value `Fintype.card V` when the target is unreachable. List paths
from the source describe the same reachable set as the closure of residual steps.

Shortest paths have no repeated vertices, and each arc on a shortest path
increases the distance from its source by one. The module also defines longest
paths among simple residual source-to-sink paths.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 4.3.3 and Section 4.12.
-/

public section

namespace NetworkFlow

variable {V A : Type}

/-- A residual `s,t`-path is shortest when no other residual `s,t`-path has fewer arcs. -/
@[expose]
def IsShortestResidualSTPath
    (tail head : A → V) (c x : A → ℝ) (s t : V) (P : List (ResidualArc A)) : Prop :=
  IsResidualSTPath tail head c x s t P ∧
    ∀ Q : List (ResidualArc A), IsResidualSTPath tail head c x s t Q → P.length ≤ Q.length

/-- A generalized residual path is either an empty path at a single vertex or a nonempty
realized residual path between the prescribed endpoints. -/
@[expose]
def IsResidualPathBetween
    (tail head : A → V) (c x : A → ℝ) (u v : V) (P : List (ResidualArc A)) : Prop :=
  (P = [] ∧ u = v) ∨ IsResidualSTPath tail head c x u v P

/-- The empty list is the generalized residual path from a vertex to
itself. -/
lemma isResidualPathBetween_nil
    (tail head : A → V) (c x : A → ℝ) (u : V) :
    IsResidualPathBetween tail head c x u u [] := by
  -- The generalized predicate was designed so that the zero-length case is explicit.
  exact Or.inl ⟨rfl, rfl⟩

/-- For distinct endpoints, the generalized residual-path predicate
agrees with the nonempty `s,t`-path predicate. -/
lemma isResidualSTPath_iff_isResidualPathBetween
    (tail head : A → V) (c x : A → ℝ) {s t : V} (hst : s ≠ t)
    (P : List (ResidualArc A)) :
    IsResidualSTPath tail head c x s t P ↔
      IsResidualPathBetween tail head c x s t P := by
  constructor
  · intro hP
    -- Distinct endpoints rule out the empty-path branch, so the old predicate is enough.
    exact Or.inr hP
  · intro hP
    -- The generalized predicate only adds the empty-path case, which is impossible here.
    rcases hP with hnil | hpath
    · rcases hnil with ⟨hPnil, hst_eq⟩
      subst hPnil
      exact False.elim (hst hst_eq)
    · exact hpath

/-- The residual distance is the minimum generalized residual-path
length, with the default value `|V|` when the target is unreachable. -/
@[expose]
noncomputable def residualDistance [Fintype V]
    (tail head : A → V) (c x : A → ℝ) (u v : V) : ℕ :=
  let _ : Decidable (∃ P : List (ResidualArc A), IsResidualPathBetween tail head c x u v P) :=
    Classical.propDecidable _
  if _h : ∃ P : List (ResidualArc A), IsResidualPathBetween tail head c x u v P then
    sInf
      {n : ℕ |
        ∃ P : List (ResidualArc A), IsResidualPathBetween tail head c x u v P ∧ P.length = n}
  else
    Fintype.card V

/-- The visited vertex list of a residual arc list is empty for the empty list. Otherwise it
starts with the first tail and then gives the head of each arc in order. -/
@[expose]
def residualPathVertices
    (tail head : A → V) : List (ResidualArc A) → List V
  | [] => []
  | a :: P => ResidualArc.tail tail head a :: (a :: P).map (ResidualArc.head tail head)

/-- A residual `s,t`-path is simple when it visits no vertex twice. -/
@[expose]
def IsSimpleResidualSTPath
    (tail head : A → V) (c x : A → ℝ) (s t : V) (P : List (ResidualArc A)) : Prop :=
  IsResidualSTPath tail head c x s t P ∧ (residualPathVertices tail head P).Nodup

/-- A simple residual `s,t`-path is longest when no other simple residual `s,t`-path for the
same capacities and flow uses more arcs. -/
@[expose]
def IsLongestSimpleResidualSTPath
    (tail head : A → V) (c x : A → ℝ) (s t : V) (P : List (ResidualArc A)) : Prop :=
  IsSimpleResidualSTPath tail head c x s t P ∧
    ∀ Q : List (ResidualArc A), IsSimpleResidualSTPath tail head c x s t Q → Q.length ≤ P.length

/-- When no generalized residual path exists, the residual distance
uses the default terminal value `|V|`. -/
lemma residualDistance_eq_card_of_no_path [Fintype V]
    (tail head : A → V) (c x : A → ℝ) (u v : V)
    (h : ¬ ∃ P : List (ResidualArc A), IsResidualPathBetween tail head c x u v P) :
    residualDistance tail head c x u v = Fintype.card V := by
  -- The definition takes the default branch exactly in the unreachable case.
  classical
  simp [residualDistance, h]

/-- Every concrete generalized residual path gives an upper bound on
the residual distance between its endpoints. -/
lemma residualDistance_le_length_of_path [Fintype V]
    (tail head : A → V) (c x : A → ℝ) {u v : V} {P : List (ResidualArc A)}
    (hP : IsResidualPathBetween tail head c x u v P) :
    residualDistance tail head c x u v ≤ P.length := by
  -- In the reachable branch, the infimum is below the length of every realized path.
  classical
  let S : Set ℕ := {n : ℕ |
    ∃ Q : List (ResidualArc A), IsResidualPathBetween tail head c x u v Q ∧ Q.length = n}
  have hreachable : ∃ Q : List (ResidualArc A), IsResidualPathBetween tail head c x u v Q :=
    ⟨P, hP⟩
  have hdist : residualDistance tail head c x u v = sInf S := by
    simp [residualDistance, hreachable, S]
  have hsInf_le : sInf S ≤ P.length := by
    exact Nat.sInf_le ⟨P, hP, rfl⟩
  simpa [hdist] using hsInf_le

/-- When a generalized residual path exists, the residual distance is
realized by one with minimal length. -/
lemma existsPathBetweenRealizingResidualDistance [Fintype V]
    (tail head : A → V) (c x : A → ℝ) {u v : V}
    (hpath : ∃ P : List (ResidualArc A), IsResidualPathBetween tail head c x u v P) :
    ∃ P : List (ResidualArc A),
      IsResidualPathBetween tail head c x u v P ∧
        P.length = residualDistance tail head c x u v ∧
        ∀ Q : List (ResidualArc A),
          IsResidualPathBetween tail head c x u v Q → P.length ≤ Q.length := by
  -- Extract a witness at the infimum and record that every other realized path lies above it.
  classical
  let S : Set ℕ := {n : ℕ |
    ∃ Q : List (ResidualArc A), IsResidualPathBetween tail head c x u v Q ∧ Q.length = n}
  have hS_nonempty : S.Nonempty := by
    rcases hpath with ⟨P, hP⟩
    exact ⟨P.length, ⟨P, hP, rfl⟩⟩
  have hsInf_mem : sInf S ∈ S := Nat.sInf_mem hS_nonempty
  rcases hsInf_mem with ⟨P, hP, hlen⟩
  refine ⟨P, hP, ?_, ?_⟩
  · -- Rewrite the selected infimum witness back into the residual-distance definition.
    have hdist : residualDistance tail head c x u v = sInf S := by
      simp [residualDistance, hpath, S]
    exact hlen.trans hdist.symm
  · intro Q hQ
    -- Every realized path contributes an admissible length above the infimum.
    have hsInf_le : sInf S ≤ Q.length := by
      exact Nat.sInf_le ⟨Q, hQ, rfl⟩
    rwa [← hlen] at hsInf_le

/-- A nonempty realized residual path contributes exactly one more
vertex than arc. -/
lemma residualPathVertices_length_eq_add_one
    (tail head : A → V) {P : List (ResidualArc A)} (hP : P ≠ []) :
    (residualPathVertices tail head P).length = P.length + 1 := by
  -- Expanding the vertex list on a nonempty path exposes the single initial tail vertex.
  cases P with
  | nil =>
      exact False.elim (hP rfl)
  | cons a P =>
      simp [residualPathVertices]

/-- Every residual step already comes with a concrete active residual
arc witness whose endpoints realize that step. -/
private lemma exists_residual_arc_of_step
    (tail head : A → V) (c x : A → ℝ) {u v : V}
    (hstep : ResidualStep tail head c x u v) :
    ∃ a : ResidualArc A,
      ResidualArc.tail tail head a = u ∧
        ResidualArc.head tail head a = v ∧
        IsActiveResidualArc c x a := by
  -- Unpack the step witness directly into its oriented-edge realization.
  rcases hstep with ⟨a, ha_active, ha_tail, ha_head⟩
  exact ⟨a, ha_tail, ha_head, ha_active⟩

/-- Prepending one active residual arc to a generalized residual path
with matching endpoint data yields a longer generalized residual path. -/
lemma IsResidualPathBetween.cons
    (tail head : A → V) (c x : A → ℝ) {u v w : V} {a : ResidualArc A}
    (ha_tail : ResidualArc.tail tail head a = u)
    (ha_head : ResidualArc.head tail head a = v)
    (ha_active : IsActiveResidualArc c x a)
    {P : List (ResidualArc A)}
    (hP : IsResidualPathBetween tail head c x v w P) :
    IsResidualPathBetween tail head c x u w (a :: P) := by
  -- Split according to whether the suffix path is empty or already a realized nonempty path.
  rcases hP with hP_nil | hP_path
  · rcases hP_nil with ⟨hP_nil, hvw⟩
    subst hP_nil
    subst hvw
    refine Or.inr ?_
    refine ⟨by simp, ?_, ?_, ?_, List.isChain_singleton _⟩
    · intro b hb
      rcases List.mem_singleton.mp hb with rfl
      exact ha_active
    · simpa [ha_tail]
    · simpa [ha_head]
  · rcases hP_path with ⟨hP_ne, hP_active, hP_head, hP_last, hP_chain⟩
    cases P with
    | nil =>
        exact False.elim (hP_ne rfl)
    | cons b Q =>
        refine Or.inr ?_
        have hlink : ResidualArc.head tail head a = ResidualArc.tail tail head b := by
          have hb_tail : some (ResidualArc.tail tail head b) = some v := by
            simpa using hP_head
          injection hb_tail with hb_tail_eq
          simpa [ha_head] using hb_tail_eq.symm
        refine ⟨by simp, ?_, ?_, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ha_active
          · exact hP_active z hz'
        · simpa [ha_tail]
        · simpa using hP_last
        · exact hP_chain.cons_cons hlink

/-- Appending one active residual arc to a generalized residual path
with matching endpoint data yields a longer generalized residual path. -/
lemma IsResidualPathBetween.snoc
    (tail head : A → V) (c x : A → ℝ) {u v w : V} {a : ResidualArc A}
    (ha_tail : ResidualArc.tail tail head a = v)
    (ha_head : ResidualArc.head tail head a = w)
    (ha_active : IsActiveResidualArc c x a)
    {P : List (ResidualArc A)}
    (hP : IsResidualPathBetween tail head c x u v P) :
    IsResidualPathBetween tail head c x u w (P ++ [a]) := by
  -- Split on the empty-prefix case, then append the final active arc to the realized suffix.
  rcases hP with hP_nil | hP_path
  · rcases hP_nil with ⟨hP_nil, huv⟩
    subst hP_nil
    subst huv
    refine Or.inr ?_
    refine ⟨by simp, ?_, ?_, ?_, List.isChain_singleton _⟩
    · intro b hb
      rcases List.mem_singleton.mp hb with rfl
      exact ha_active
    · simpa [ha_tail]
    · simpa [ha_head]
  · rcases hP_path with ⟨hP_ne, hP_active, hP_head, hP_last, hP_chain⟩
    refine Or.inr ?_
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hP_active b hb
      · rcases List.mem_singleton.mp hb with rfl
        exact ha_active
    · simpa [List.head?_append_of_ne_nil P hP_ne] using hP_head
    · -- The appended singleton contributes the new terminal head vertex.
      have hlast : (P ++ [a]).getLast? = some a := by
        simpa using List.getLast?_append_cons P a ([] : List (ResidualArc A))
      simpa [hlast, ha_head]
    · -- The chain glues at the old endpoint `v`, which is the tail of the appended arc.
      refine hP_chain.append (List.isChain_singleton _) ?_
      intro b hb_last z hz_head
      have hz_eq : z = a := by
        simpa using hz_head.symm
      subst hz_eq
      rcases List.mem_getLast?_eq_getLast hb_last with ⟨hP_ne', rfl⟩
      have hlast_head :
          ResidualArc.head tail head (P.getLast hP_ne') = v := by
        have :
            some (ResidualArc.head tail head (P.getLast hP_ne')) = some v := by
          simpa [List.getLast?_eq_getLast_of_ne_nil hP_ne'] using hP_last
        exact Option.some.inj this
      simpa [ha_tail] using hlast_head

/-- The vertices reachable from `s` in the residual digraph of the current flow. This uses the
generalized residual-path predicate, so the zero-length path keeps `s` on the reachable side. -/
@[expose]
def reachableFromSource
    (tail head : A → V) (c x : A → ℝ) (s : V) : Set V :=
  {v | ∃ P : List (ResidualArc A), NetworkFlow.IsResidualPathBetween tail head c x s v P}

/-- The source belongs to its residual-reachable side by the empty path. -/
@[simp] theorem source_mem_reachableFromSource
    (tail head : A → V) (c x : A → ℝ) (s : V) :
    s ∈ reachableFromSource tail head c x s := by
  exact ⟨[], NetworkFlow.isResidualPathBetween_nil tail head c x s⟩

/-- Reachability from `s` is closed under one residual step
when reachability is expressed by generalized residual paths. -/
theorem mem_reachableFromSource_of_step
    (tail head : A → V) (c x : A → ℝ) (s u v : V)
    (hu : u ∈ reachableFromSource tail head c x s)
    (hstep : ResidualStep tail head c x u v) :
    v ∈ reachableFromSource tail head c x s := by
  -- Extend any realized generalized path to `u` by the concrete residual step from `u` to `v`.
  rcases hu with ⟨P, hP⟩
  rcases hstep with ⟨a, ha_active, ha_tail, ha_head⟩
  exact ⟨P ++ [a], IsResidualPathBetween.snoc tail head c x ha_tail ha_head ha_active hP⟩

/-- Generalized residual list paths and reflexive transitive residual reachability define the
same set of vertices. -/
theorem reachableFromSource_eq_residualReachableSet
    (tail head : A → V) (c x : A → ℝ) (s : V) :
    reachableFromSource tail head c x s = residualReachableSet tail head c x s := by
  ext v
  constructor
  · rintro ⟨P, hnil | hP⟩
    · rcases hnil with ⟨_, rfl⟩
      exact Relation.ReflTransGen.refl
    · exact (IsResidualSTPath.transGen tail head c x hP).to_reflTransGen
  · intro hv
    change Relation.ReflTransGen (ResidualStep tail head c x) s v at hv
    induction hv with
    | refl => exact source_mem_reachableFromSource tail head c x s
    | tail _ hstep ih => exact mem_reachableFromSource_of_step tail head c x s _ _ ih hstep

/-- Concatenating two generalized residual paths with matching middle
vertex yields a generalized residual path between the outer endpoints. -/
lemma IsResidualPathBetween.append
    (tail head : A → V) (c x : A → ℝ) {u v w : V}
    {P Q : List (ResidualArc A)}
    (hP : IsResidualPathBetween tail head c x u v P)
    (hQ : IsResidualPathBetween tail head c x v w Q) :
    IsResidualPathBetween tail head c x u w (P ++ Q) := by
  -- Split on the empty-path branches; otherwise glue the two realized residual paths at `v`.
  rcases hP with hP_nil | hP_path
  · rcases hP_nil with ⟨rfl, rfl⟩
    simpa using hQ
  · rcases hQ with hQ_nil | hQ_path
    · rcases hQ_nil with ⟨rfl, rfl⟩
      rw [List.append_nil]
      exact Or.inr hP_path
    · rcases hP_path with ⟨hP_ne, hP_active, hP_head, hP_last, hP_chain⟩
      rcases hQ_path with ⟨hQ_ne, hQ_active, hQ_head, hQ_last, hQ_chain⟩
      refine Or.inr ?_
      refine ⟨by
        intro happ
        exact hP_ne ((List.append_eq_nil_iff.mp happ).1), ?_, ?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with haP | haQ
        · exact hP_active a haP
        · exact hQ_active a haQ
      · simpa [List.head?_append_of_ne_nil P hP_ne] using hP_head
      · simpa [List.getLast?_append_of_ne_nil P hQ_ne] using hQ_last
      · cases Q with
        | nil =>
            exact False.elim (hQ_ne rfl)
        | cons b Q' =>
            have hhead_b : ResidualArc.tail tail head b = v := by
              have : some (ResidualArc.tail tail head b) = some v := by
                simpa using hQ_head
              exact Option.some.inj this
            refine hP_chain.append hQ_chain ?_
            intro a ha_last z hz_head
            have hz_eq : z = b := by
              simpa [List.head?] using hz_head.symm
            subst hz_eq
            rcases List.mem_getLast?_eq_getLast ha_last with ⟨hP_ne', rfl⟩
            have hlast_v : ResidualArc.head tail head (P.getLast hP_ne') = v := by
              have :
                  some (ResidualArc.head tail head (P.getLast hP_ne')) = some v := by
                simpa [List.getLast?_eq_getLast_of_ne_nil hP_ne'] using hP_last
              exact Option.some.inj this
            simpa [hhead_b] using hlast_v

/-- Splitting a realized residual path at one of its arcs yields
generalized prefix and suffix residual paths at that arc's endpoints. -/
lemma IsResidualSTPath.splitAtMember
    (tail head : A → V) (c x : A → ℝ) {s t : V}
    {P : List (ResidualArc A)} {a : ResidualArc A}
    (hP : IsResidualSTPath tail head c x s t P)
    (ha : a ∈ P) :
    ∃ P₁ P₂,
      P = P₁ ++ a :: P₂ ∧
        IsResidualPathBetween tail head c x s (ResidualArc.tail tail head a) P₁ ∧
        IsResidualPathBetween tail head c x (ResidualArc.head tail head a) t P₂ := by
  -- Induct on the realized path and stop when the chosen arc reaches the head of the list.
  rcases hP with ⟨hP_ne, hP_active, hP_head, hP_last, hP_chain⟩
  cases P with
  | nil =>
      exact False.elim (hP_ne rfl)
  | cons b P =>
      rcases List.mem_cons.mp ha with rfl | ha_tail
      · refine ⟨[], P, by simp, ?_, ?_⟩
        · have hs : s = ResidualArc.tail tail head a := by
            have : some (ResidualArc.tail tail head a) = some s := by
              simpa using hP_head
            exact (Option.some.inj this).symm
          exact Or.inl ⟨rfl, hs⟩
        · cases P with
          | nil =>
              have ht : ResidualArc.head tail head a = t := by
                have : some (ResidualArc.head tail head a) = some t := by
                  simpa using hP_last
                exact Option.some.inj this
              exact Or.inl ⟨rfl, ht⟩
          | cons d Q =>
              have hlink : ResidualArc.head tail head a = ResidualArc.tail tail head d := by
                exact hP_chain.rel
              have htail_active :
                  ∀ z ∈ d :: Q, IsActiveResidualArc c x z := by
                intro z hz
                exact hP_active z (by simp [hz])
              have htail_path :
                  IsResidualSTPath tail head c x (ResidualArc.tail tail head d) t (d :: Q) := by
                refine ⟨by simp, htail_active, by simp, hP_last, hP_chain.tail⟩
              have hsuffix' :
                  IsResidualPathBetween tail head c x
                    (ResidualArc.tail tail head d) t (d :: Q) :=
                Or.inr htail_path
              simpa [hlink] using hsuffix'
      · cases P with
        | nil =>
            cases ha_tail
        | cons d Q =>
            have hs : ResidualArc.tail tail head b = s := by
              have : some (ResidualArc.tail tail head b) = some s := by
                simpa using hP_head
              exact Option.some.inj this
            have hb_active : IsActiveResidualArc c x b := hP_active b (by simp)
            have hlink : ResidualArc.head tail head b = ResidualArc.tail tail head d := by
              exact hP_chain.rel
            have htail_active :
                ∀ z ∈ d :: Q, IsActiveResidualArc c x z := by
              intro z hz
              exact hP_active z (by simp [hz])
            have htail_path :
                IsResidualSTPath tail head c x (ResidualArc.tail tail head d) t (d :: Q) := by
              refine ⟨by simp, htail_active, by simp, hP_last, hP_chain.tail⟩
            rcases IsResidualSTPath.splitAtMember tail head c x htail_path ha_tail with
              ⟨P₁, P₂, hdecomp, hprefix, hsuffix⟩
            have hprefix' :
                IsResidualPathBetween tail head c x
                  (ResidualArc.head tail head b) (ResidualArc.tail tail head a) P₁ := by
              simpa [hlink] using hprefix
            refine ⟨b :: P₁, P₂, ?_, ?_, hsuffix⟩
            · simpa [hdecomp, List.cons_append]
            · exact IsResidualPathBetween.cons tail head c x hs rfl hb_active hprefix'

/-- Any finite chain of residual steps can be realized by a generalized
residual path whose number of arcs is one less than the number of listed vertices. -/
private lemma exists_residual_path_between_of_vertex_chain
    (tail head : A → V) (c x : A → ℝ) :
    ∀ {L : List V} (hL_ne : L ≠ []),
      List.IsChain (ResidualStep tail head c x) L →
        ∃ P : List (ResidualArc A),
          IsResidualPathBetween tail head c x (L.head hL_ne) (L.getLast hL_ne) P ∧
            P.length + 1 = L.length
  | [], hL_ne, _ => False.elim (hL_ne rfl)
  | [u], _, _ =>
      -- A singleton vertex list realizes the empty generalized path at that vertex.
      ⟨[], isResidualPathBetween_nil tail head c x u, by simp⟩
  | u :: v :: W, _, hchain => by
      -- Realize the first residual step, then prepend that arc to the recursive tail path.
      have huv : ResidualStep tail head c x u v := by
        exact (List.isChain_cons.mp hchain).1 _ (by simp)
      have htail : List.IsChain (ResidualStep tail head c x) (v :: W) := by
        exact (List.isChain_cons.mp hchain).2
      rcases exists_residual_arc_of_step tail head c x huv with
        ⟨a, ha_tail, ha_head, ha_active⟩
      rcases exists_residual_path_between_of_vertex_chain tail head c x (L := v :: W)
          (by simp) htail with ⟨P, hP, hlen⟩
      refine ⟨a :: P, IsResidualPathBetween.cons tail head c x ha_tail ha_head ha_active hP, ?_⟩
      calc
        (a :: P).length + 1 = P.length + 2 := by simp
        _ = (v :: W).length + 1 := by omega
        _ = (u :: v :: W).length := by simp

/-- The ordered vertex list of a realized residual path forms a chain
of residual steps from the source endpoint to the sink endpoint. -/
private lemma residual_path_vertices_is_step_chain
    (tail head : A → V) (c x : A → ℝ) {u v : V} {P : List (ResidualArc A)}
    (hP : IsResidualSTPath tail head c x u v P) :
    List.IsChain (ResidualStep tail head c x) (residualPathVertices tail head P) := by
  -- Induct on the realized path and turn each active residual arc into the matching step.
  rcases hP with ⟨hP_ne, hP_active, _, hP_last, hP_chain⟩
  cases P with
  | nil =>
      exact False.elim (hP_ne rfl)
  | cons a P =>
      have hstep_a :
          ResidualStep tail head c x
            (ResidualArc.tail tail head a) (ResidualArc.head tail head a) := by
        exact ⟨a, hP_active a (by simp), rfl, rfl⟩
      cases P with
      | nil =>
          simpa [residualPathVertices] using (List.isChain_pair.2 hstep_a)
      | cons b Q =>
          have hlink : ResidualArc.head tail head a = ResidualArc.tail tail head b := by
            exact hP_chain.rel
          have htail_active :
              ∀ z ∈ b :: Q, IsActiveResidualArc c x z := by
            intro z hz
            exact hP_active z (by simp [hz])
          have htail_path :
              IsResidualSTPath tail head c x (ResidualArc.tail tail head b) v (b :: Q) := by
            refine ⟨by simp, htail_active, by simp, hP_last, hP_chain.tail⟩
          have htail_chain :=
            residual_path_vertices_is_step_chain tail head c x htail_path
          have hstep_ab :
              ResidualStep tail head c x
                (ResidualArc.tail tail head a) (ResidualArc.tail tail head b) := by
            simpa [hlink] using hstep_a
          have hcons :
              List.IsChain (ResidualStep tail head c x)
                (ResidualArc.tail tail head a :: residualPathVertices tail head (b :: Q)) := by
            refine List.IsChain.cons htail_chain ?_
            intro y hy
            have hy' : ResidualArc.tail tail head b = y := by
              simpa [residualPathVertices] using hy
            simpa [hy'] using hstep_ab
          simpa [residualPathVertices, hlink] using hcons

/-- The first vertex on the visited-vertex list of a realized residual
path is its source endpoint. -/
private lemma residual_path_vertices_head
    (tail head : A → V) (c x : A → ℝ) {u v : V} {P : List (ResidualArc A)}
    (hP : IsResidualSTPath tail head c x u v P) :
    (residualPathVertices tail head P).head? = some u := by
  -- The first visited vertex is the residual tail of the first arc.
  rcases hP with ⟨hP_ne, _, hP_head, _, _⟩
  cases P with
  | nil =>
      exact False.elim (hP_ne rfl)
  | cons a P =>
      simpa [residualPathVertices] using hP_head

/-- The last vertex on the visited-vertex list of a realized residual
path is its sink endpoint. -/
private lemma residual_path_vertices_getLast
    (tail head : A → V) (c x : A → ℝ) {u v : V} {P : List (ResidualArc A)}
    (hP : IsResidualSTPath tail head c x u v P) :
    (residualPathVertices tail head P).getLast? = some v := by
  -- Drop the initial source vertex; the last visited vertex is still the path endpoint.
  rcases hP with ⟨hP_ne, hP_active, _, hP_last, hP_chain⟩
  cases P with
  | nil =>
      exact False.elim (hP_ne rfl)
  | cons a P =>
      cases P with
      | nil =>
          simpa [residualPathVertices] using hP_last
      | cons b Q =>
          have hlink : ResidualArc.head tail head a = ResidualArc.tail tail head b := by
            exact hP_chain.rel
          have htail_active :
              ∀ z ∈ b :: Q, IsActiveResidualArc c x z := by
            intro z hz
            exact hP_active z (by simp [hz])
          have htail_path :
              IsResidualSTPath tail head c x (ResidualArc.tail tail head b) v (b :: Q) := by
            refine ⟨by simp, htail_active, by simp, hP_last, hP_chain.tail⟩
          have htail_last :=
            residual_path_vertices_getLast tail head c x htail_path
          simpa [residualPathVertices, hlink] using htail_last

/-- Every duplicate in a list yields a decomposition with two explicit
occurrences of the repeated element. -/
private lemma duplicate_decomposition {α : Type*} {x : α} {L : List α}
    (hdup : List.Duplicate x L) :
    ∃ L₁ L₂ L₃ : List α, L = L₁ ++ x :: L₂ ++ x :: L₃ := by
  -- Induct on the duplicate witness and expose the second copy of `x`.
  induction hdup with
  | @cons_mem l hmem =>
      have hsplit : ∃ L₂ L₃ : List α, l = L₂ ++ x :: L₃ := by
        revert hmem
        induction l with
        | nil =>
            intro hmem
            cases hmem
        | cons y l ih =>
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hmem_tail
            · exact ⟨[], l, by simp⟩
            · rcases ih hmem_tail with ⟨L₂, L₃, hEq⟩
              exact ⟨y :: L₂, L₃, by simp [hEq, List.cons_append]⟩
      rcases hsplit with ⟨L₂, L₃, hEq⟩
      exact ⟨[], L₂, L₃, by simpa [hEq]⟩
  | @cons_duplicate y l hdup ih =>
      rcases ih with ⟨L₁, L₂, L₃, hEq⟩
      exact ⟨y :: L₁, L₂, L₃, by simp [hEq, List.cons_append]⟩

/-- Removing a closed middle segment between two equal vertices in a
vertex chain preserves the residual-step chain property. -/
private lemma shorten_residual_step_chain
    (tail head : A → V) (c x : A → ℝ)
    {L₁ L₂ L₃ : List V} {w : V}
    (hchain : List.IsChain (ResidualStep tail head c x) (L₁ ++ w :: L₂ ++ w :: L₃)) :
    List.IsChain (ResidualStep tail head c x) (L₁ ++ w :: L₃) := by
  -- Split at the first and second copies of `w`, then discard the closed middle segment.
  have hsplit₁ :
      List.IsChain (ResidualStep tail head c x) (L₁ ++ [w]) ∧
        List.IsChain (ResidualStep tail head c x) (w :: (L₂ ++ w :: L₃)) := by
    have hchain' :
        List.IsChain (ResidualStep tail head c x) (L₁ ++ (w :: (L₂ ++ w :: L₃))) := by
      simpa [List.append_assoc] using hchain
    exact
      (List.isChain_split (R := ResidualStep tail head c x) (c := w)
        (l₁ := L₁) (l₂ := L₂ ++ w :: L₃)).1 hchain'
  have hsplit₂ :
      List.IsChain (ResidualStep tail head c x) (w :: (L₂ ++ [w])) ∧
        List.IsChain (ResidualStep tail head c x) (w :: L₃) := by
    exact
      (List.isChain_cons_split (R := ResidualStep tail head c x) (a := w) (c := w)
        (l₁ := L₂) (l₂ := L₃)).1 hsplit₁.2
  have hfinal :
      List.IsChain (ResidualStep tail head c x) (L₁ ++ (w :: L₃)) := by
    exact
      (List.isChain_split (R := ResidualStep tail head c x) (c := w)
        (l₁ := L₁) (l₂ := L₃)).2 ⟨hsplit₁.1, hsplit₂.2⟩
  simpa [List.append_assoc] using hfinal

/-- A shortest realized residual path cannot revisit a vertex, because
deleting the closed subwalk between two equal visited vertices yields a strictly shorter
generalized residual path with the same endpoints. -/
private lemma shortenResidualPathBetweenOfDuplicateVertex
    (tail head : A → V) (c x : A → ℝ) {u v : V} {P : List (ResidualArc A)}
    (hP : IsResidualSTPath tail head c x u v P)
    {w : V} (hdup : List.Duplicate w (residualPathVertices tail head P)) :
    ∃ Q : List (ResidualArc A),
      IsResidualPathBetween tail head c x u v Q ∧
        Q.length < P.length := by
  -- Remove the closed segment between two equal visited vertices and realize the shorter chain.
  have hP_ne : P ≠ [] := hP.1
  have hverts_len :
      (residualPathVertices tail head P).length = P.length + 1 :=
    residualPathVertices_length_eq_add_one tail head hP_ne
  rcases duplicate_decomposition hdup with ⟨L₁, L₂, L₃, hdecomp⟩
  have hshort_chain :
      List.IsChain (ResidualStep tail head c x) (L₁ ++ w :: L₃) := by
    have hchain :=
      residual_path_vertices_is_step_chain tail head c x hP
    have hchain' :
        List.IsChain (ResidualStep tail head c x) (L₁ ++ w :: L₂ ++ w :: L₃) := by
      simpa [hdecomp, List.append_assoc] using hchain
    exact
      shorten_residual_step_chain tail head c x (L₁ := L₁) (L₂ := L₂) (L₃ := L₃)
        (w := w) hchain'
  have hshort_ne : L₁ ++ w :: L₃ ≠ [] := by
    simp
  rcases exists_residual_path_between_of_vertex_chain tail head c x
      (L := L₁ ++ w :: L₃) hshort_ne hshort_chain with
    ⟨Q, hQ_between, hQ_len⟩
  have hhead_opt_long :
      (L₁ ++ w :: L₂ ++ w :: L₃).head? = some u := by
    simpa [hdecomp] using residual_path_vertices_head tail head c x hP
  have hhead_opt_short :
      (L₁ ++ w :: L₃).head? = some u := by
    cases L₁ with
    | nil =>
        simpa using hhead_opt_long
    | cons a L₁ =>
        simpa using hhead_opt_long
  have hlast_opt_long :
      (L₁ ++ w :: L₂ ++ w :: L₃).getLast? = some v := by
    simpa [hdecomp] using residual_path_vertices_getLast tail head c x hP
  have hlast_opt_short :
      (L₁ ++ w :: L₃).getLast? = some v := by
    have hsuffix_ne : (w :: L₃) ≠ [] := by simp
    calc
      (L₁ ++ w :: L₃).getLast? = (w :: L₃).getLast? := by
        simpa using List.getLast?_append_of_ne_nil L₁ hsuffix_ne
      _ = (L₁ ++ w :: L₂ ++ w :: L₃).getLast? := by
        symm
        simpa [List.append_assoc] using
          List.getLast?_append_of_ne_nil (L₁ ++ w :: L₂) hsuffix_ne
      _ = some v := hlast_opt_long
  have hhead_eq : (L₁ ++ w :: L₃).head hshort_ne = u := by
    cases L₁ with
    | nil =>
        have : w = u := by
          have htmp : some w = some u := by simpa using hhead_opt_short
          exact Option.some.inj htmp
        simpa [this]
    | cons a L₁ =>
        have : a = u := by
          have htmp : some a = some u := by simpa using hhead_opt_short
          exact Option.some.inj htmp
        simpa [this]
  have hlast_eq : (L₁ ++ w :: L₃).getLast hshort_ne = v := by
    have : some ((L₁ ++ w :: L₃).getLast hshort_ne) = some v := by
      simpa [List.getLast?_eq_getLast_of_ne_nil hshort_ne] using hlast_opt_short
    exact Option.some.inj this
  have hshorter_vertices :
      (L₁ ++ w :: L₃).length < (L₁ ++ w :: L₂ ++ w :: L₃).length := by
    have hlen :
        (L₁ ++ w :: L₂ ++ w :: L₃).length =
          (L₁ ++ w :: L₃).length + (L₂.length + 1) := by
      simp [List.length_append, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    rw [hlen]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  have hQ_lt : Q.length < P.length := by
    have hlong_len :
        (L₁ ++ w :: L₂ ++ w :: L₃).length = P.length + 1 := by
      simpa [hdecomp] using hverts_len
    have hQ_lt_succ : Q.length + 1 < P.length + 1 := by
      calc
        Q.length + 1 = (L₁ ++ w :: L₃).length := hQ_len
        _ < (L₁ ++ w :: L₂ ++ w :: L₃).length := hshorter_vertices
        _ = P.length + 1 := hlong_len
    omega
  refine ⟨Q, ?_, hQ_lt⟩
  -- The shortened chain keeps the original source and sink endpoints.
  simpa [hhead_eq, hlast_eq] using hQ_between

/-- Every shortest residual path between distinct endpoints has length
strictly smaller than `|V|`. -/
lemma shortest_residual_path_length_lt_card_vertices [Fintype V]
    (tail head : A → V) (c x : A → ℝ) {u v : V} (huv : u ≠ v)
    {P : List (ResidualArc A)}
    (hP_between : IsResidualPathBetween tail head c x u v P)
    (hP_shortest :
      ∀ Q : List (ResidualArc A),
        IsResidualPathBetween tail head c x u v Q → P.length ≤ Q.length) :
    P.length < Fintype.card V := by
  -- Distinct endpoints force a nonempty realized path, whose visited-vertex list must be nodup.
  have hP : IsResidualSTPath tail head c x u v P :=
    (isResidualSTPath_iff_isResidualPathBetween tail head c x huv P).2 hP_between
  have hP_ne : P ≠ [] := hP.1
  let L := residualPathVertices tail head P
  have hL_len : L.length = P.length + 1 :=
    residualPathVertices_length_eq_add_one tail head hP_ne
  have hL_nodup : L.Nodup := by
    by_contra hL_not_nodup
    rcases (List.exists_duplicate_iff_not_nodup).2 hL_not_nodup with ⟨w, hdup⟩
    rcases shortenResidualPathBetweenOfDuplicateVertex tail head c x hP hdup with
      ⟨Q, hQ_between, hQ_lt⟩
    have hmin := hP_shortest Q hQ_between
    exact (Nat.not_lt_of_ge hmin) hQ_lt
  have hL_card : L.length ≤ Fintype.card V := List.Nodup.length_le_card hL_nodup
  omega

/-- Residual distances are always bounded above by the total number of
vertices. -/
lemma residualDistanceLeCardVertices [Fintype V]
    (tail head : A → V) (c x : A → ℝ) (u v : V) :
    residualDistance tail head c x u v ≤ Fintype.card V := by
  -- Reachable pairs have a shortest realizing path, and unreachable pairs use the default value.
  by_cases hpath : ∃ P : List (ResidualArc A), IsResidualPathBetween tail head c x u v P
  · by_cases huv : u = v
    · subst huv
      have hnil : IsResidualPathBetween tail head c x u u [] :=
        isResidualPathBetween_nil tail head c x u
      have hzero : residualDistance tail head c x u u = 0 := by
        simpa using residualDistance_le_length_of_path tail head c x hnil
      rw [hzero]
      exact Nat.zero_le _
    · rcases existsPathBetweenRealizingResidualDistance tail head c x hpath with
        ⟨P, hP_between, hP_len, hP_shortest⟩
      have hlt : P.length < Fintype.card V :=
        shortest_residual_path_length_lt_card_vertices
          tail head c x huv hP_between hP_shortest
      rw [← hP_len]
      exact Nat.le_of_lt hlt
  · rw [residualDistance_eq_card_of_no_path tail head c x u v hpath]

/-- Every active residual arc satisfies the basic triangle inequalities
for the source and sink distance labels. -/
lemma residualDistanceTriangleOfActiveArc [Fintype V]
    (tail head : A → V) (c x : A → ℝ) (s t : V) {a : ResidualArc A}
    (ha_active : IsActiveResidualArc c x a) :
    residualDistance tail head c x s (ResidualArc.head tail head a) ≤
        residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 ∧
      residualDistance tail head c x (ResidualArc.tail tail head a) t ≤
        residualDistance tail head c x (ResidualArc.head tail head a) t + 1 := by
  constructor
  · -- Realize a shortest path to the arc tail, then append the active arc.
    by_cases hpath :
        ∃ P : List (ResidualArc A),
          IsResidualPathBetween tail head c x s (ResidualArc.tail tail head a) P
    · rcases existsPathBetweenRealizingResidualDistance tail head c x hpath with
        ⟨P, hP_between, hP_len, hP_shortest⟩
      have hPa :
          IsResidualPathBetween tail head c x s (ResidualArc.head tail head a) (P ++ [a]) :=
        IsResidualPathBetween.snoc tail head c x rfl rfl ha_active hP_between
      have hbound :
          residualDistance tail head c x s (ResidualArc.head tail head a) ≤ (P ++ [a]).length :=
        residualDistance_le_length_of_path tail head c x hPa
      rw [List.length_append, List.length_singleton, hP_len] at hbound
      simpa [Nat.add_assoc] using hbound
    · calc
        residualDistance tail head c x s (ResidualArc.head tail head a)
            ≤ Fintype.card V :=
          residualDistanceLeCardVertices tail head c x s (ResidualArc.head tail head a)
        _ ≤ Fintype.card V + 1 := Nat.le_succ _
        _ =
            residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 := by
          rw [residualDistance_eq_card_of_no_path tail head c x
            s (ResidualArc.tail tail head a) hpath]
  · -- Realize a shortest path from the arc head to the sink, then prepend the active arc.
    by_cases hpath :
        ∃ P : List (ResidualArc A),
          IsResidualPathBetween tail head c x (ResidualArc.head tail head a) t P
    · rcases existsPathBetweenRealizingResidualDistance tail head c x hpath with
        ⟨P, hP_between, hP_len, hP_shortest⟩
      have haP :
          IsResidualPathBetween tail head c x (ResidualArc.tail tail head a) t (a :: P) :=
        IsResidualPathBetween.cons tail head c x rfl rfl ha_active hP_between
      have hbound :
          residualDistance tail head c x (ResidualArc.tail tail head a) t ≤ (a :: P).length :=
        residualDistance_le_length_of_path tail head c x haP
      rw [List.length_cons, hP_len] at hbound
      simpa [Nat.add_assoc] using hbound
    · calc
        residualDistance tail head c x (ResidualArc.tail tail head a) t
            ≤ Fintype.card V :=
          residualDistanceLeCardVertices tail head c x (ResidualArc.tail tail head a) t
        _ ≤ Fintype.card V + 1 := Nat.le_succ _
        _ =
            residualDistance tail head c x (ResidualArc.head tail head a) t + 1 := by
          rw [residualDistance_eq_card_of_no_path tail head c x
            (ResidualArc.head tail head a) t hpath]

/-- The residual distance from a vertex to itself is zero, realized by
the empty generalized residual path. -/
lemma residualDistanceSelf [Fintype V]
    (tail head : A → V) (c x : A → ℝ) (u : V) :
    residualDistance tail head c x u u = 0 := by
  -- The empty generalized residual path gives a zero upper bound, forcing equality in `ℕ`.
  have hzero :
      residualDistance tail head c x u u ≤ 0 :=
    residualDistance_le_length_of_path tail head c x
      (isResidualPathBetween_nil tail head c x u)
  exact Nat.eq_zero_of_le_zero hzero

/-- Routing through an intermediate vertex bounds the total residual
distance by the sum of the source-to-middle and middle-to-sink residual distances. -/
lemma residualDistanceLeAddOfIntermediate [Fintype V]
    (tail head : A → V) (c x : A → ℝ) (s m t : V) :
    residualDistance tail head c x s t ≤
      residualDistance tail head c x s m + residualDistance tail head c x m t := by
  -- Realize shortest generalized paths to and from the middle vertex when they exist, and use
  -- the default `|V|` branch otherwise.
  by_cases hsm : ∃ P : List (ResidualArc A), IsResidualPathBetween tail head c x s m P
  · by_cases hmt : ∃ P : List (ResidualArc A), IsResidualPathBetween tail head c x m t P
    · rcases existsPathBetweenRealizingResidualDistance tail head c x hsm with
        ⟨P, hP, hP_len, _⟩
      rcases existsPathBetweenRealizingResidualDistance tail head c x hmt with
        ⟨Q, hQ, hQ_len, _⟩
      have hPQ : IsResidualPathBetween tail head c x s t (P ++ Q) :=
        IsResidualPathBetween.append tail head c x hP hQ
      have hbound :
          residualDistance tail head c x s t ≤ (P ++ Q).length :=
        residualDistance_le_length_of_path tail head c x hPQ
      rw [List.length_append, hP_len, hQ_len] at hbound
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hbound
    · calc
        residualDistance tail head c x s t ≤ Fintype.card V :=
          residualDistanceLeCardVertices tail head c x s t
        _ ≤ residualDistance tail head c x s m + Fintype.card V :=
          Nat.le_add_left _ _
        _ = residualDistance tail head c x s m + residualDistance tail head c x m t := by
          rw [residualDistance_eq_card_of_no_path tail head c x m t hmt]
  · calc
      residualDistance tail head c x s t ≤ Fintype.card V :=
        residualDistanceLeCardVertices tail head c x s t
      _ ≤ Fintype.card V + residualDistance tail head c x m t :=
        Nat.le_add_right _ _
      _ = residualDistance tail head c x s m + residualDistance tail head c x m t := by
        rw [residualDistance_eq_card_of_no_path tail head c x s m hsm]

/-- A shortest realized residual `s,t`-path has length equal to the
residual distance between its endpoints. -/
lemma shortestResidualPathLengthEqResidualDistance [Fintype V]
    (tail head : A → V) (c x : A → ℝ) {s t : V} (hst : s ≠ t)
    {P : List (ResidualArc A)}
    (hPshort : IsShortestResidualSTPath tail head c x s t P) :
    residualDistance tail head c x s t = P.length := by
  -- Compare the chosen shortest realized path with a realizing witness for the distance infimum.
  have hP_between :
      IsResidualPathBetween tail head c x s t P :=
    (isResidualSTPath_iff_isResidualPathBetween tail head c x hst P).1 hPshort.1
  have hdist_le :
      residualDistance tail head c x s t ≤ P.length :=
    residualDistance_le_length_of_path tail head c x hP_between
  rcases existsPathBetweenRealizingResidualDistance tail head c x ⟨P, hP_between⟩ with
    ⟨Q, hQ_between, hQ_len, hQ_shortest⟩
  have hQ : IsResidualSTPath tail head c x s t Q :=
    (isResidualSTPath_iff_isResidualPathBetween tail head c x hst Q).2 hQ_between
  have hlen_le : P.length ≤ Q.length := hPshort.2 Q hQ
  exact Nat.le_antisymm hdist_le (by simpa [hQ_len] using hlen_le)

/-- Replacing the prefix of a shortest residual path by any other
generalized path to the same split vertex cannot shorten the total path. -/
private lemma shortestResidualPathPrefixReplacementNotShorter
    (tail head : A → V) (c x : A → ℝ) {s t : V} (hst : s ≠ t)
    {P : List (ResidualArc A)} (hPshort : IsShortestResidualSTPath tail head c x s t P)
    {a : ResidualArc A} {P₁ P₂ Q : List (ResidualArc A)}
    (hdecomp : P = P₁ ++ a :: P₂)
    (hsuffix : IsResidualPathBetween tail head c x (ResidualArc.head tail head a) t P₂)
    (hQ : IsResidualPathBetween tail head c x s (ResidualArc.tail tail head a) Q) :
    P₁.length ≤ Q.length := by
  -- Turn the replacement `Q ++ (a :: P₂)` into a realized `s,t`-path and invoke shortestness.
  have ha_mem : a ∈ P := by
    rw [hdecomp]
    simp
  have ha_active : IsActiveResidualArc c x a := hPshort.1.2.1 a ha_mem
  have htail :
      IsResidualPathBetween tail head c x (ResidualArc.tail tail head a) t (a :: P₂) :=
    IsResidualPathBetween.cons tail head c x rfl rfl ha_active hsuffix
  have hreplace :
      IsResidualPathBetween tail head c x s t (Q ++ (a :: P₂)) :=
    IsResidualPathBetween.append tail head c x hQ htail
  have hreplace_st : IsResidualSTPath tail head c x s t (Q ++ (a :: P₂)) :=
    (isResidualSTPath_iff_isResidualPathBetween tail head c x hst _).2 hreplace
  have hlen : P.length ≤ (Q ++ (a :: P₂)).length := hPshort.2 _ hreplace_st
  rw [hdecomp, List.length_append, List.length_cons, List.length_append, List.length_cons] at hlen
  omega

/-- Replacing the suffix of a shortest residual path by any other
generalized path from the split vertex to the sink cannot shorten the total path. -/
private lemma shortestResidualPathSuffixReplacementNotShorter
    (tail head : A → V) (c x : A → ℝ) {s t : V} (hst : s ≠ t)
    {P : List (ResidualArc A)} (hPshort : IsShortestResidualSTPath tail head c x s t P)
    {a : ResidualArc A} {P₁ P₂ Q : List (ResidualArc A)}
    (hdecomp : P = P₁ ++ a :: P₂)
    (hprefix : IsResidualPathBetween tail head c x s (ResidualArc.tail tail head a) P₁)
    (hQ : IsResidualPathBetween tail head c x (ResidualArc.head tail head a) t Q) :
    P₂.length ≤ Q.length := by
  -- Turn the replacement `P₁ ++ a :: Q` into a realized `s,t`-path and invoke shortestness.
  have ha_mem : a ∈ P := by
    rw [hdecomp]
    simp
  have ha_active : IsActiveResidualArc c x a := hPshort.1.2.1 a ha_mem
  have htail :
      IsResidualPathBetween tail head c x (ResidualArc.tail tail head a) t (a :: Q) :=
    IsResidualPathBetween.cons tail head c x rfl rfl ha_active hQ
  have hreplace :
      IsResidualPathBetween tail head c x s t (P₁ ++ (a :: Q)) :=
    IsResidualPathBetween.append tail head c x hprefix htail
  have hreplace_st : IsResidualSTPath tail head c x s t (P₁ ++ (a :: Q)) :=
    (isResidualSTPath_iff_isResidualPathBetween tail head c x hst _).2 hreplace
  have hlen : P.length ≤ (P₁ ++ (a :: Q)).length := hPshort.2 _ hreplace_st
  rw [hdecomp, List.length_append, List.length_cons, List.length_append, List.length_cons] at hlen
  omega

/-- Every arc on a shortest residual `s,t`-path advances the source
distance by one and decreases the sink distance by one. -/
lemma shortestResidualPathMemberDistanceEqualities [Fintype V]
    (tail head : A → V) (c x : A → ℝ) {s t : V} (hst : s ≠ t)
    {P : List (ResidualArc A)} (hPshort : IsShortestResidualSTPath tail head c x s t P)
    {a : ResidualArc A} (ha : a ∈ P) :
    residualDistance tail head c x s (ResidualArc.head tail head a) =
        residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 ∧
      residualDistance tail head c x (ResidualArc.tail tail head a) t =
        residualDistance tail head c x (ResidualArc.head tail head a) t + 1 := by
  -- Split the chosen shortest path once, then identify the prefix and suffix lengths with the
  -- corresponding residual distances.
  have ha_active : IsActiveResidualArc c x a := hPshort.1.2.1 a ha
  have htriangle := residualDistanceTriangleOfActiveArc tail head c x s t ha_active
  rcases IsResidualSTPath.splitAtMember tail head c x hPshort.1 ha with
    ⟨P₁, P₂, hdecomp, hprefix, hsuffix⟩
  have hprefix_dist_le :
      residualDistance tail head c x s (ResidualArc.tail tail head a) ≤ P₁.length :=
    residualDistance_le_length_of_path tail head c x hprefix
  rcases existsPathBetweenRealizingResidualDistance tail head c x ⟨P₁, hprefix⟩ with
    ⟨Q₁, hQ₁, hQ₁_len, hQ₁_short⟩
  have hprefix_len_le :
      P₁.length ≤ residualDistance tail head c x s (ResidualArc.tail tail head a) := by
    have hbound :
        P₁.length ≤ Q₁.length :=
      shortestResidualPathPrefixReplacementNotShorter tail head c x hst hPshort
        hdecomp hsuffix hQ₁
    simpa [hQ₁_len] using hbound
  have hprefix_len :
      P₁.length = residualDistance tail head c x s (ResidualArc.tail tail head a) :=
    Nat.le_antisymm hprefix_len_le hprefix_dist_le
  have hsuffix_dist_le :
      residualDistance tail head c x (ResidualArc.head tail head a) t ≤ P₂.length :=
    residualDistance_le_length_of_path tail head c x hsuffix
  rcases existsPathBetweenRealizingResidualDistance tail head c x ⟨P₂, hsuffix⟩ with
    ⟨Q₂, hQ₂, hQ₂_len, hQ₂_short⟩
  have hsuffix_len_le :
      P₂.length ≤ residualDistance tail head c x (ResidualArc.head tail head a) t := by
    have hbound :
        P₂.length ≤ Q₂.length :=
      shortestResidualPathSuffixReplacementNotShorter tail head c x hst hPshort
        hdecomp hprefix hQ₂
    simpa [hQ₂_len] using hbound
  have hsuffix_len :
      P₂.length = residualDistance tail head c x (ResidualArc.head tail head a) t :=
    Nat.le_antisymm hsuffix_len_le hsuffix_dist_le
  have hst_len :
      residualDistance tail head c x s t = P.length :=
    shortestResidualPathLengthEqResidualDistance tail head c x hst hPshort
  have htotal :
      residualDistance tail head c x s t =
        residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 +
          residualDistance tail head c x (ResidualArc.head tail head a) t := by
    calc
      residualDistance tail head c x s t = P.length := hst_len
      _ = (P₁ ++ a :: P₂).length := by rw [hdecomp]
      _ = P₁.length + 1 + P₂.length := by
        simp [List.length_append, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ =
          residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 +
            residualDistance tail head c x (ResidualArc.head tail head a) t := by
        rw [hprefix_len, hsuffix_len]
  have hsource_concat :
      residualDistance tail head c x s t ≤
        residualDistance tail head c x s (ResidualArc.head tail head a) +
          residualDistance tail head c x (ResidualArc.head tail head a) t := by
    -- Realize a shortest path from `s` to the arc head and append the fixed suffix.
    have hhead_between :
        IsResidualPathBetween tail head c x s (ResidualArc.head tail head a) (P₁ ++ [a]) :=
      IsResidualPathBetween.snoc tail head c x rfl rfl ha_active hprefix
    rcases existsPathBetweenRealizingResidualDistance tail head c x ⟨P₁ ++ [a], hhead_between⟩ with
      ⟨Q, hQ, hQ_len, _⟩
    have happend :
        IsResidualPathBetween tail head c x s t (Q ++ P₂) :=
      IsResidualPathBetween.append tail head c x hQ hsuffix
    have hbound :
        residualDistance tail head c x s t ≤ (Q ++ P₂).length :=
      residualDistance_le_length_of_path tail head c x happend
    rw [List.length_append, hQ_len, hsuffix_len] at hbound
    exact hbound
  have hsource_total_le :
      residualDistance tail head c x s (ResidualArc.head tail head a) +
          residualDistance tail head c x (ResidualArc.head tail head a) t ≤
        residualDistance tail head c x s t := by
    -- The active-arc triangle inequality gives the reverse bound after adding the sink suffix.
    calc
      residualDistance tail head c x s (ResidualArc.head tail head a) +
          residualDistance tail head c x (ResidualArc.head tail head a) t
          ≤
            (residualDistance tail head c x s (ResidualArc.tail tail head a) + 1) +
              residualDistance tail head c x (ResidualArc.head tail head a) t := by
        exact Nat.add_le_add_right htriangle.1 _
      _ = residualDistance tail head c x s t := by
        simpa [Nat.add_assoc] using htotal.symm
  have hsource_eq_sum :
      residualDistance tail head c x s (ResidualArc.head tail head a) +
          residualDistance tail head c x (ResidualArc.head tail head a) t =
        residualDistance tail head c x s t :=
    Nat.le_antisymm hsource_total_le hsource_concat
  have hsource_eq :
      residualDistance tail head c x s (ResidualArc.head tail head a) =
        residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 := by
    apply Nat.add_right_cancel
    calc
      residualDistance tail head c x s (ResidualArc.head tail head a) +
          residualDistance tail head c x (ResidualArc.head tail head a) t
          = residualDistance tail head c x s t := hsource_eq_sum
      _ =
          residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 +
            residualDistance tail head c x (ResidualArc.head tail head a) t := htotal
  have hsink_concat :
      residualDistance tail head c x s t ≤
        residualDistance tail head c x s (ResidualArc.tail tail head a) +
          residualDistance tail head c x (ResidualArc.tail tail head a) t := by
    -- Realize a shortest path from the arc tail to `t` and append it to the fixed prefix.
    have htail_between :
        IsResidualPathBetween tail head c x (ResidualArc.tail tail head a) t (a :: P₂) :=
      IsResidualPathBetween.cons tail head c x rfl rfl ha_active hsuffix
    rcases existsPathBetweenRealizingResidualDistance tail head c x ⟨a :: P₂, htail_between⟩ with
      ⟨Q, hQ, hQ_len, _⟩
    have happend :
        IsResidualPathBetween tail head c x s t (P₁ ++ Q) :=
      IsResidualPathBetween.append tail head c x hprefix hQ
    have hbound :
        residualDistance tail head c x s t ≤ (P₁ ++ Q).length :=
      residualDistance_le_length_of_path tail head c x happend
    rw [List.length_append, hprefix_len, hQ_len] at hbound
    exact hbound
  have hsink_eq :
      residualDistance tail head c x (ResidualArc.tail tail head a) t =
        residualDistance tail head c x (ResidualArc.head tail head a) t + 1 := by
    have hsink_lower :
        residualDistance tail head c x (ResidualArc.head tail head a) t + 1 ≤
          residualDistance tail head c x (ResidualArc.tail tail head a) t := by
      have hcalc :
          residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 +
              residualDistance tail head c x (ResidualArc.head tail head a) t ≤
            residualDistance tail head c x s (ResidualArc.tail tail head a) +
              residualDistance tail head c x (ResidualArc.tail tail head a) t := by
        calc
          residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 +
              residualDistance tail head c x (ResidualArc.head tail head a) t
              = residualDistance tail head c x s t := htotal.symm
          _ ≤
              residualDistance tail head c x s (ResidualArc.tail tail head a) +
                residualDistance tail head c x (ResidualArc.tail tail head a) t := hsink_concat
      omega
    exact Nat.le_antisymm htriangle.2 hsink_lower
  exact ⟨hsource_eq, hsink_eq⟩

/-- Every arc on a shortest residual `s,t`-path splits the total
residual distance into its source-side prefix length, one traversed arc, and its sink-side
suffix length. -/
lemma shortestResidualPathMemberTotalEquality [Fintype V]
    (tail head : A → V) (c x : A → ℝ) {s t : V} (hst : s ≠ t)
    {P : List (ResidualArc A)} (hPshort : IsShortestResidualSTPath tail head c x s t P)
    {a : ResidualArc A} (ha : a ∈ P) :
    residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 +
        residualDistance tail head c x (ResidualArc.head tail head a) t =
      residualDistance tail head c x s t := by
  -- Split the shortest path at `a`, identify the prefix and suffix lengths with distances, and
  -- then rewrite the total path length through that decomposition.
  rcases IsResidualSTPath.splitAtMember tail head c x hPshort.1 ha with
    ⟨P₁, P₂, hdecomp, hprefix, hsuffix⟩
  have hprefix_dist_le :
      residualDistance tail head c x s (ResidualArc.tail tail head a) ≤ P₁.length :=
    residualDistance_le_length_of_path tail head c x hprefix
  rcases existsPathBetweenRealizingResidualDistance tail head c x ⟨P₁, hprefix⟩ with
    ⟨Q₁, hQ₁, hQ₁_len, _⟩
  have hprefix_len_le :
      P₁.length ≤ residualDistance tail head c x s (ResidualArc.tail tail head a) := by
    have hbound :
        P₁.length ≤ Q₁.length :=
      shortestResidualPathPrefixReplacementNotShorter tail head c x hst hPshort
        hdecomp hsuffix hQ₁
    simpa [hQ₁_len] using hbound
  have hprefix_len :
      P₁.length = residualDistance tail head c x s (ResidualArc.tail tail head a) :=
    Nat.le_antisymm hprefix_len_le hprefix_dist_le
  have hsuffix_dist_le :
      residualDistance tail head c x (ResidualArc.head tail head a) t ≤ P₂.length :=
    residualDistance_le_length_of_path tail head c x hsuffix
  rcases existsPathBetweenRealizingResidualDistance tail head c x ⟨P₂, hsuffix⟩ with
    ⟨Q₂, hQ₂, hQ₂_len, _⟩
  have hsuffix_len_le :
      P₂.length ≤ residualDistance tail head c x (ResidualArc.head tail head a) t := by
    have hbound :
        P₂.length ≤ Q₂.length :=
      shortestResidualPathSuffixReplacementNotShorter tail head c x hst hPshort
        hdecomp hprefix hQ₂
    simpa [hQ₂_len] using hbound
  have hsuffix_len :
      P₂.length = residualDistance tail head c x (ResidualArc.head tail head a) t :=
    Nat.le_antisymm hsuffix_len_le hsuffix_dist_le
  have hst_len :
      residualDistance tail head c x s t = P.length :=
    shortestResidualPathLengthEqResidualDistance tail head c x hst hPshort
  calc
    residualDistance tail head c x s (ResidualArc.tail tail head a) + 1 +
        residualDistance tail head c x (ResidualArc.head tail head a) t
        = P₁.length + 1 + P₂.length := by
      rw [hprefix_len, hsuffix_len]
    _ = (P₁ ++ a :: P₂).length := by
      simp [List.length_append, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    _ = P.length := by rw [hdecomp]
    _ = residualDistance tail head c x s t := hst_len.symm

end NetworkFlow
