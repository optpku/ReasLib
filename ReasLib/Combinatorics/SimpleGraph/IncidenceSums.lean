/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.Incidence
public import ReasLib.Combinatorics.SimpleGraph.IncidentFinset
public import ReasLib.Combinatorics.SimpleGraph.Cuts
public import ReasLib.Combinatorics.SimpleGraph.SubgraphIncidence
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sums of incident edge weights

Multiplying the vertex-by-edge incidence matrix by a vector of edge
weights gives the sum of incident weights at each vertex. Summing over
a vertex subset counts internal edges twice and cut edges once. The same
identity holds for the sum of degrees by assigning unit weight to each edge.

A matching contributes at most one at each vertex, and a perfect matching
contributes exactly one. If the total edge weight is half the number of
vertices and the incident sums are at least one, every incident sum is one.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapters 4 and 7.
-/

public section

noncomputable section

open scoped BigOperators Classical Matrix

namespace SimpleGraph

universe u

variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- Evaluating `A_G x` at a vertex is the incidence-filter sum at that
vertex. -/
lemma edgeIncMatrix_mulVec_apply
    (x : G.edgeSet → ℝ) (v : V) :
    ((G.edgeIncMatrix ℝ).mulVec x) v =
      (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x := by
  -- Expand the restricted incidence matrix and rewrite each entry as a `0/1` indicator.
  rw [SimpleGraph.edgeIncMatrix, Matrix.mulVec, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro e he
  by_cases h : (e : Sym2 V) ∈ G.incidenceSet v
  · simp [G.incMatrix_of_mem_incidenceSet (R := ℝ) h, h]
  · simp [G.incMatrix_of_notMem_incidenceSet (R := ℝ) h, h]

/-- The edges with at least one endpoint in `S`, regarded as a finset
of edge coordinates of `G`. -/
private def oddSetIncidentEdgeFinset (S : Finset V) : Finset G.edgeSet :=
  Finset.univ.filter fun e : G.edgeSet ↦ ∃ v ∈ S, (e : Sym2 V) ∈ G.incidenceFinset v

/-- The endpoint finset of an edge-coordinate is its unordered pair of
canonical `Sym2.out` endpoints. -/
private lemma edge_toFinset_eq_pair (e : G.edgeSet) :
    ((e : Sym2 V).toFinset) = {e.1.out.1, e.1.out.2} := by
  -- Rewrite the edge through its canonical `Sym2.out` endpoints.
  calc
    ((e : Sym2 V).toFinset) = (s(e.1.out.1, e.1.out.2)).toFinset := by
      simpa [e.1.out_eq]
    _ = {e.1.out.1, e.1.out.2} := Sym2.toFinset_mk_eq

/-- Filtering the two-point endpoint finset `{a, b}` by membership in
`S` has cardinality `2`, `1`, or `0` according as both, one, or none of the endpoints lie in `S`.
-/
private lemma pair_filter_card_of_ne
    (a b : V) (hab : a ≠ b) (S : Finset V) :
    (((({a, b} : Finset V).filter fun v ↦ v ∈ (S : Set V)).card : ℕ) : ℝ) =
      if a ∈ (S : Set V) ∧ b ∈ (S : Set V) then 2
      else if a ∈ (S : Set V) ∨ b ∈ (S : Set V) then 1 else 0 := by
  -- Split into the four endpoint-membership cases and let `simp` normalize the filtered pair.
  by_cases ha : a ∈ (S : Set V)
  · by_cases hb : b ∈ (S : Set V)
    · have hfilter :
          (({a, b} : Finset V).filter fun v ↦ v ∈ (S : Set V)) = ({a, b} : Finset V) := by
          ext v
          constructor
          · intro hv
            simpa using (Finset.mem_filter.mp hv).1
          · intro hv
            refine Finset.mem_filter.mpr ⟨hv, ?_⟩
            rcases Finset.mem_insert.mp hv with rfl | hvb
            · simpa using ha
            · have hvb' : v = b := by simpa using hvb
              subst hvb'
              simpa using hb
      rw [hfilter]
      simp [ha, hb, hab]
    · have hfilter :
          (({a, b} : Finset V).filter fun v ↦ v ∈ (S : Set V)) = ({a} : Finset V) := by
          ext v
          constructor
          · intro hv
            rcases Finset.mem_filter.mp hv with ⟨hvpair, hvS⟩
            rw [Finset.mem_singleton]
            rcases Finset.mem_insert.mp hvpair with rfl | hvb
            · rfl
            · have hvb' : v = b := by simpa using hvb
              subst hvb'
              exact (hb (by simpa using hvS)).elim
          · intro hv
            have hv' : v = a := by simpa using hv
            subst hv'
            refine Finset.mem_filter.mpr ⟨?_, ?_⟩
            · simp
            · simpa using ha
      rw [hfilter]
      simp [ha, hb]
  · by_cases hb : b ∈ (S : Set V)
    · have hfilter :
          (({a, b} : Finset V).filter fun v ↦ v ∈ (S : Set V)) = ({b} : Finset V) := by
          ext v
          constructor
          · intro hv
            rcases Finset.mem_filter.mp hv with ⟨hvpair, hvS⟩
            rw [Finset.mem_singleton]
            rcases Finset.mem_insert.mp hvpair with hva | hvb
            · subst hva
              exact (ha (by simpa using hvS)).elim
            · simpa using hvb
          · intro hv
            have hv' : v = b := by simpa using hv
            subst hv'
            refine Finset.mem_filter.mpr ⟨?_, ?_⟩
            · simp [hab]
            · simpa using hb
      rw [hfilter]
      simp [ha, hb]
    · have hfilter :
          (({a, b} : Finset V).filter fun v ↦ v ∈ (S : Set V)) = (∅ : Finset V) := by
          ext v
          constructor
          · intro hv
            rcases Finset.mem_filter.mp hv with ⟨hvpair, hvS⟩
            rcases Finset.mem_insert.mp hvpair with hva | hvb
            · subst hva
              exact (ha (by simpa using hvS)).elim
            · have hvb' : v = b := by simpa using hvb
              subst hvb'
              exact (hb (by simpa using hvS)).elim
          · intro hv
            simpa using hv
      rw [hfilter]
      simp [ha, hb]

/-- An induced edge is characterized by both canonical endpoints lying
in the chosen vertex set. -/
lemma mem_inducedEdgeFinset_endpoints_iff
    (S : Set V) (e : G.edgeSet) :
    e ∈ (G.inducedEdgeCoordFinset S) ↔ e.1.out.1 ∈ S ∧ e.1.out.2 ∈ S := by
  have hadj : G.Adj e.1.out.1 e.1.out.2 := by
    have he : s(e.1.out.1, e.1.out.2) ∈ G.edgeSet := by
      simpa [e.1.out_eq] using e.prop
    exact (SimpleGraph.mem_edgeSet (G := G) (v := e.1.out.1) (w := e.1.out.2)).1 he
  -- Rewrite induced-edge membership through the canonical endpoint presentation of `e`.
  rw [mem_inducedEdgeCoordFinset_iff, ← e.1.out_eq, SimpleGraph.Subgraph.mem_edgeSet]
  simp [SimpleGraph.Subgraph.induce, hadj]

/-- A cut edge is characterized by the two canonical endpoints lying on
opposite sides of the chosen vertex set. -/
private lemma mem_cutEdgeFinset_endpoints_iff
    (S : Set V) (e : G.edgeSet) :
    e ∈ (G.cutEdgeFinset S) ↔
      (e.1.out.1 ∈ S ∧ e.1.out.2 ∉ S) ∨ (e.1.out.2 ∈ S ∧ e.1.out.1 ∉ S) := by
  constructor
  · intro he
    rcases (mem_cutEdgeFinset_iff (G := G) (S := S) (e := e)).1 he with ⟨u, hu, v, hv, huv⟩
    -- Normalize the witness edge equality to the canonical endpoints of `e`.
    rw [← e.1.out_eq] at huv
    rw [Sym2.eq_iff] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact (mem_cutEdgeFinset_iff (G := G) (S := S) (e := e)).2
        ⟨e.1.out.1, h₁, e.1.out.2, h₂, e.1.out_eq⟩
    · exact (mem_cutEdgeFinset_iff (G := G) (S := S) (e := e)).2
        ⟨e.1.out.2, h₁, e.1.out.1, h₂, Sym2.eq_swap.trans e.1.out_eq⟩

/-- An induced edge cannot simultaneously lie in the cut of the same
vertex set. -/
private lemma not_mem_cutEdgeFinset_of_mem_inducedEdgeFinset
    {S : Set V} {e : G.edgeSet} (he : e ∈ (G.inducedEdgeCoordFinset S)) :
    e ∉ (G.cutEdgeFinset S) := by
  rcases (mem_inducedEdgeFinset_endpoints_iff (G := G) S e).1 he with ⟨h₁, h₂⟩
  intro hcut
  rcases (mem_cutEdgeFinset_endpoints_iff (G := G) S e).1 hcut with
    (⟨_, h₂'⟩ | ⟨_, h₁'⟩)
  · exact h₂' h₂
  · exact h₁' h₁

/-- An edge belongs to `oddSetIncidentEdgeFinset S` exactly when one of
its two concrete endpoints lies in `S`. -/
private lemma mem_oddSetIncidentEdgeFinset_iff
    (S : Finset V) (e : G.edgeSet) :
    e ∈ oddSetIncidentEdgeFinset (G := G) S ↔
      e.1.out.1 ∈ (S : Set V) ∨ e.1.out.2 ∈ (S : Set V) := by
  rw [oddSetIncidentEdgeFinset, Finset.mem_filter]
  constructor
  · rintro ⟨_, v, hvS, hvInc⟩
    have hvMem : v ∈ (e : Sym2 V) := by
      exact
        (G.edge_mem_incidenceSet_iff (a := v) (e := e)).1
          ((G.mem_incidenceFinset (v := v) (e := (e : Sym2 V))).1 hvInc)
    rw [← e.1.out_eq] at hvMem
    rw [Sym2.mem_iff] at hvMem
    rcases hvMem with rfl | rfl
    · exact Or.inl (by simpa using hvS)
    · exact Or.inr (by simpa using hvS)
  · intro h
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases h with h₁ | h₂
    · refine ⟨e.1.out.1, by simpa using h₁, ?_⟩
      exact
        (G.mem_incidenceFinset (v := e.1.out.1) (e := (e : Sym2 V))).2
          ((G.edge_mem_incidenceSet_iff (a := e.1.out.1) (e := e)).2 (Sym2.out_fst_mem _))
    · refine ⟨e.1.out.2, by simpa using h₂, ?_⟩
      exact
        (G.mem_incidenceFinset (v := e.1.out.2) (e := (e : Sym2 V))).2
          ((G.edge_mem_incidenceSet_iff (a := e.1.out.2) (e := e)).2 (Sym2.out_snd_mem _))

/-- An edge incident to `S` is either internal to `S` or crosses the
cut of `S`. -/
private lemma mem_oddSetIncidentEdgeFinset_iff_mem_induced_or_cut
    (S : Finset V) (e : G.edgeSet) :
    e ∈ oddSetIncidentEdgeFinset (G := G) S ↔
      e ∈ (G.inducedEdgeCoordFinset (S : Set V)) ∨ e ∈ (G.cutEdgeFinset (S : Set V)) := by
  constructor
  · intro he
    rcases (mem_oddSetIncidentEdgeFinset_iff (G := G) S e).1 he with h₁ | h₂
    · by_cases h₂S : e.1.out.2 ∈ (S : Set V)
      · exact Or.inl <|
          (mem_inducedEdgeFinset_endpoints_iff (G := G) (S : Set V) e).2 ⟨h₁, h₂S⟩
      · exact Or.inr <|
          (mem_cutEdgeFinset_endpoints_iff (G := G) (S : Set V) e).2 (Or.inl ⟨h₁, h₂S⟩)
    · by_cases h₁S : e.1.out.1 ∈ (S : Set V)
      · exact Or.inl <|
          (mem_inducedEdgeFinset_endpoints_iff (G := G) (S : Set V) e).2 ⟨h₁S, h₂⟩
      · exact Or.inr <|
          (mem_cutEdgeFinset_endpoints_iff (G := G) (S : Set V) e).2 (Or.inr ⟨h₂, h₁S⟩)
  · intro he
    rcases he with hind | hcut
    · exact
        (mem_oddSetIncidentEdgeFinset_iff (G := G) S e).2
          (Or.inl ((mem_inducedEdgeFinset_endpoints_iff (G := G) (S : Set V) e).1 hind).1)
    · rcases (mem_cutEdgeFinset_endpoints_iff (G := G) (S : Set V) e).1 hcut with
        (⟨h₁, _⟩ | ⟨h₂, _⟩)
      · exact (mem_oddSetIncidentEdgeFinset_iff (G := G) S e).2 (Or.inl h₁)
      · exact (mem_oddSetIncidentEdgeFinset_iff (G := G) S e).2 (Or.inr h₂)

/-- The edges incident to `S` split disjointly into the edges induced
by `S` and the cut edges of `S`. -/
private lemma oddSetIncidentEdgeFinset_sum_eq_induced_add_cut
    (S : Finset V) (x : G.edgeSet → ℝ) :
    (oddSetIncidentEdgeFinset (G := G) S).sum x =
      (G.inducedEdgeCoordFinset (S : Set V)).sum x + (G.cutEdgeFinset (S : Set V)).sum x := by
  have hUnion :
      oddSetIncidentEdgeFinset (G := G) S = (G.inducedEdgeCoordFinset (S : Set V)) ∪ (G.cutEdgeFinset (S : Set V)) := by
    ext e
    simp [mem_oddSetIncidentEdgeFinset_iff_mem_induced_or_cut]
  have hDisj : Disjoint (G.inducedEdgeCoordFinset (S : Set V)) (G.cutEdgeFinset (S : Set V)) := by
    rw [Finset.disjoint_left]
    intro e he hind
    exact not_mem_cutEdgeFinset_of_mem_inducedEdgeFinset (G := G) he hind
  -- Split the incident-edge sum along the disjoint induced/cut partition.
  rw [hUnion, Finset.sum_union hDisj]

/-- Filtering the vertices of `S` that lie on an edge agrees with
filtering the endpoint finset of that edge by membership in `S`. -/
private lemma edge_filter_eq_endpoint_filter
    (S : Finset V) (e : G.edgeSet) :
    S.filter (fun v ↦ v ∈ (e : Sym2 V)) =
      ((e : Sym2 V).toFinset.filter fun v ↦ v ∈ (S : Set V)) := by
  -- Both sides describe the finite intersection `S ∩ ((e : Sym2 V).toFinset)`.
  ext v
  simpa [Finset.mem_filter, and_comm] using
    (show v ∈ S.filter (fun w ↦ w ∈ (e : Sym2 V)) ↔
      v ∈ ((e : Sym2 V).toFinset.filter fun w ↦ w ∈ (S : Set V)) by
        simp [Finset.mem_filter, Sym2.mem_toFinset])

/-- The filtered endpoint cardinality of an edge is the sum of the
incident-edge indicator and the induced-edge indicator. -/
private lemma endpoint_filter_card_eq_incident_add_induced
    (S : Finset V) (e : G.edgeSet) :
    ((((e : Sym2 V).toFinset.filter fun v : V ↦ v ∈ (S : Set V)).card : ℕ) : ℝ) =
      (if e ∈ oddSetIncidentEdgeFinset (G := G) S then 1 else 0) +
        if e ∈ (G.inducedEdgeCoordFinset (S : Set V)) then 1 else 0 := by
  have hne : e.1.out.1 ≠ e.1.out.2 := by
    have hadj : G.Adj e.1.out.1 e.1.out.2 := by
      have he : s(e.1.out.1, e.1.out.2) ∈ G.edgeSet := by
        simpa [e.1.out_eq] using e.prop
      exact (SimpleGraph.mem_edgeSet (G := G) (v := e.1.out.1) (w := e.1.out.2)).1 he
    exact G.ne_of_adj hadj
  -- Compute the filtered endpoint cardinality by case-splitting on the two endpoints.
  rw [edge_toFinset_eq_pair (G := G) e, pair_filter_card_of_ne _ _ hne]
  by_cases h₁ : e.1.out.1 ∈ (S : Set V)
  · by_cases h₂ : e.1.out.2 ∈ (S : Set V)
    · norm_num [h₁, h₂, mem_oddSetIncidentEdgeFinset_iff, mem_inducedEdgeFinset_endpoints_iff]
    · norm_num [h₁, h₂, mem_oddSetIncidentEdgeFinset_iff, mem_inducedEdgeFinset_endpoints_iff]
  · by_cases h₂ : e.1.out.2 ∈ (S : Set V)
    · norm_num [h₁, h₂, mem_oddSetIncidentEdgeFinset_iff, mem_inducedEdgeFinset_endpoints_iff]
    · norm_num [h₁, h₂, mem_oddSetIncidentEdgeFinset_iff, mem_inducedEdgeFinset_endpoints_iff]

/-- Summing the vertex-incidence equations on `S` counts each edge
incident to `S` once, plus one extra copy for each edge internal to `S`. -/
private lemma sumIncidenceOnFinset_eq_oddSetIncident_add_induced
    (S : Finset V) (x : G.edgeSet → ℝ) :
    Finset.sum S
      (fun v ↦ (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x) =
      (oddSetIncidentEdgeFinset (G := G) S).sum x + (G.inducedEdgeCoordFinset (S : Set V)).sum x := by
  calc
    Finset.sum S
        (fun v ↦ (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x) =
        Finset.sum S
          (fun v ↦ ∑ e : G.edgeSet, if (e : Sym2 V) ∈ G.incidenceFinset v then x e else 0) := by
            -- Rewrite each incidence-filter sum as a full edge-set sum with an indicator.
            refine Finset.sum_congr rfl ?_
            intro v hv
            rw [Finset.sum_filter]
    _ = Finset.sum Finset.univ
          (fun e : G.edgeSet ↦ Finset.sum S (fun v ↦ if (e : Sym2 V) ∈ G.incidenceFinset v then x e else 0)) := by
          -- Swap the vertex and edge summations.
          rw [Finset.sum_comm]
    _ = ∑ e : G.edgeSet,
          (S.filter fun v ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum (fun _ ↦ x e) := by
          -- Repackage the inner indicator sum as a filtered sum over the chosen vertices.
          refine Finset.sum_congr rfl ?_
          intro e he
          rw [Finset.sum_filter]
    _ = ∑ e : G.edgeSet,
          ((((e : Sym2 V).toFinset.filter fun v : V ↦ v ∈ (S : Set V)).card : ℕ) : ℝ) * x e := by
          -- The filtered vertex set is exactly the filtered endpoint set of `e`.
          refine Finset.sum_congr rfl ?_
          intro e he
          have hfilter :
              S.filter (fun v ↦ (e : Sym2 V) ∈ G.incidenceFinset v) =
                S.filter (fun v ↦ v ∈ (e : Sym2 V)) := by
            ext v
            simp [G.edge_mem_incidenceSet_iff]
          rw [hfilter, edge_filter_eq_endpoint_filter (G := G) S e, Finset.sum_const]
          simp [nsmul_eq_mul]
    _ = ∑ e : G.edgeSet,
          (((if e ∈ oddSetIncidentEdgeFinset (G := G) S then 1 else 0) +
              if e ∈ (G.inducedEdgeCoordFinset (S : Set V)) then 1 else 0) * x e) := by
          -- Replace the endpoint multiplicity by the incident-plus-induced decomposition.
          refine Finset.sum_congr rfl ?_
          intro e he
          rw [endpoint_filter_card_eq_incident_add_induced (G := G) S e]
    _ = ∑ e : G.edgeSet,
          ((if e ∈ oddSetIncidentEdgeFinset (G := G) S then x e else 0) +
            if e ∈ (G.inducedEdgeCoordFinset (S : Set V)) then x e else 0) := by
          -- Each `0/1` coefficient turns into the corresponding indicator term.
          refine Finset.sum_congr rfl ?_
          intro e he
          by_cases hOdd : e ∈ oddSetIncidentEdgeFinset (G := G) S <;>
            by_cases hInd : e ∈ (G.inducedEdgeCoordFinset (S : Set V)) <;>
            simp [hOdd, hInd, add_mul]
    _ = (Finset.univ.filter fun e : G.edgeSet ↦ e ∈ oddSetIncidentEdgeFinset (G := G) S).sum x +
          (Finset.univ.filter fun e : G.edgeSet ↦ e ∈ (G.inducedEdgeCoordFinset (S : Set V))).sum x := by
          rw [Finset.sum_add_distrib]
          rw [Finset.sum_filter, Finset.sum_filter]
    _ = (oddSetIncidentEdgeFinset (G := G) S).sum x + (G.inducedEdgeCoordFinset (S : Set V)).sum x := by
          simp

/-- Summing the incidence equations on `S` counts each internal edge
twice and each cut edge once. -/
lemma sum_incidence_eq_two_mul_induced_add_cut
    (S : Set V) (x : G.edgeSet → ℝ) :
    Finset.sum S.toFinset
      (fun v ↦ (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x) =
      2 * (G.inducedEdgeCoordFinset S).sum x + (G.cutEdgeFinset S).sum x := by
  calc
    Finset.sum S.toFinset
        (fun v ↦ (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x) =
        (oddSetIncidentEdgeFinset (G := G) S.toFinset).sum x + (G.inducedEdgeCoordFinset S).sum x := by
          simpa using sumIncidenceOnFinset_eq_oddSetIncident_add_induced (G := G) S.toFinset x
    _ = ((G.inducedEdgeCoordFinset (S.toFinset : Set V)).sum x + (G.cutEdgeFinset (S.toFinset : Set V)).sum x) + (G.inducedEdgeCoordFinset S).sum x := by
          rw [oddSetIncidentEdgeFinset_sum_eq_induced_add_cut (G := G) S.toFinset x]
    _ = ((G.inducedEdgeCoordFinset S).sum x + (G.cutEdgeFinset S).sum x) + (G.inducedEdgeCoordFinset S).sum x := by
          simp
    _ = 2 * (G.inducedEdgeCoordFinset S).sum x + (G.cutEdgeFinset S).sum x := by
          ring

/-- If a vertex is not covered by a subgraph, its incidence-vector sum
at that vertex is `0`. -/
lemma Subgraph.edgeIncidenceSum_eq_zero_of_notMem_verts
    {M : G.Subgraph} {v : V} (hv : v ∉ M.verts) :
    (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum
        (M.edgeIncidenceVector ℝ) = 0 := by
  -- Any positive incident coordinate would force the vertex into `M.verts`.
  refine Finset.sum_eq_zero ?_
  intro e he
  have hv_mem : v ∈ (e : Sym2 V) := by
    have he_inc : (e : Sym2 V) ∈ G.incidenceFinset v := (Finset.mem_filter.mp he).2
    simpa [SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff] using he_inc
  by_cases heM : e.1 ∈ M.edgeSet
  · exact (hv (Subgraph.mem_verts_of_mem_edge heM hv_mem)).elim
  · simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, heM]

/-- At a covered vertex of a matching, the incidence-vector sum is
exactly `1`. -/
lemma matchingIncidenceSum_eq_one_of_mem_verts
    {M : G.Subgraph} (hM : M.IsMatching) {v : V} (hv : v ∈ M.verts) :
    (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum
        (M.edgeIncidenceVector ℝ) = 1 := by
  obtain ⟨w, hvw, huniq⟩ := hM hv
  let e₀ : G.edgeSet := ⟨s(v, w), M.adj_sub hvw⟩
  have he₀_mem :
      e₀ ∈ Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v := by
    -- The unique matching edge at `v` belongs to the incidence filter.
    simp [e₀, SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff]
  have he₀_val : M.edgeIncidenceVector ℝ e₀ = 1 := by
    have he₀_edge : e₀.1 ∈ M.edgeSet := Subgraph.mem_edgeSet.2 hvw
    simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, he₀_edge]
  calc
    (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum
        (M.edgeIncidenceVector ℝ) = M.edgeIncidenceVector ℝ e₀ := by
          refine Finset.sum_eq_single_of_mem e₀ he₀_mem ?_
          intro e he he_ne
          by_cases heM : e.1 ∈ M.edgeSet
          · have hv_e : v ∈ (e : Sym2 V) := by
              have he_inc : (e : Sym2 V) ∈ G.incidenceFinset v := (Finset.mem_filter.mp he).2
              simpa [SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff]
                using he_inc
            have hAdj_e : M.Adj v (Sym2.Mem.other hv_e) := by
              exact Subgraph.mem_edgeSet.1 (by simpa [Sym2.other_spec hv_e] using heM)
            have he_eq : e.1 = e₀.1 := by
              calc
                e.1 = s(v, Sym2.Mem.other hv_e) := by symm; exact Sym2.other_spec hv_e
                _ = s(v, w) := by rw [huniq _ hAdj_e]
                _ = e₀.1 := rfl
            exact (he_ne (Subtype.ext he_eq)).elim
          · simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, heM]
    _ = 1 := he₀_val

/-- Every matching incidence sum at a vertex is bounded by `1`. -/
lemma Subgraph.IsMatching.edgeIncidenceSum_le_one
    {M : G.Subgraph} (hM : M.IsMatching) (v : V) :
    (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum
        (M.edgeIncidenceVector ℝ) ≤ 1 := by
  -- A matching contributes `1` on covered vertices and `0` on uncovered ones.
  by_cases hv : v ∈ M.verts
  · have hsum_eq_one := matchingIncidenceSum_eq_one_of_mem_verts (G := G) hM hv
    linarith
  · rw [Subgraph.edgeIncidenceSum_eq_zero_of_notMem_verts (G := G) hv]
    norm_num

/-- A perfect matching contributes exactly one incident edge at every
vertex. -/
lemma Subgraph.IsPerfectMatching.edgeIncidenceSum_eq_one
    {M : G.Subgraph} (hM : M.IsPerfectMatching) (v : V) :
    (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum
        (M.edgeIncidenceVector ℝ) = 1 := by
  -- Perfect matchings are matchings that cover every vertex.
  simpa using matchingIncidenceSum_eq_one_of_mem_verts (G := G) hM.1 (hM.2 v)

omit [Fintype V] in
/-- Any two finite enumerations of the ambient edge subtype give the same universal finset. -/
lemma edge_univ_eq_of_fintype (a b : Fintype G.edgeSet) :
    @Finset.univ G.edgeSet a = @Finset.univ G.edgeSet b :=
  congrArg (@Finset.univ G.edgeSet) (Subsingleton.elim a b)

omit [Fintype V] in
/-- The sum of edge weights incident to a vertex is independent of the edge and neighbor
enumerations and of the decision procedures used to compute its incidence finset. -/
lemma incidence_filter_sum_eq_of_fintype (x : G.edgeSet → ℝ) (v : V)
    (a b : Fintype G.edgeSet) (n₁ n₂ : Fintype (G.neighborSet v)) (d₁ d₂ : DecidableEq V) :
    ((@Finset.univ G.edgeSet a).filter
      fun e : G.edgeSet ↦ (e : Sym2 V) ∈ (letI := n₁
        letI := d₁
        letI := Fintype.ofEquiv (G.neighborSet v) (G.incidenceSetEquivNeighborSet v).symm
        G.incidenceFinset v)).sum x =
    ((@Finset.univ G.edgeSet b).filter
      fun e : G.edgeSet ↦ (e : Sym2 V) ∈ (letI := n₂
        letI := d₂
        letI := Fintype.ofEquiv (G.neighborSet v) (G.incidenceSetEquivNeighborSet v).symm
        G.incidenceFinset v)).sum x := by
  refine congrArg (fun s : Finset G.edgeSet ↦ s.sum x) ?_
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_incidenceFinset]

omit [Fintype V] in
/-- The total weight of the edges is independent of their finite enumeration. -/
lemma edge_sum_eq_of_fintype (x : G.edgeSet → ℝ) (a b : Fintype G.edgeSet) :
    (@Finset.univ G.edgeSet a).sum x = (@Finset.univ G.edgeSet b).sum x :=
  congrArg (fun s : Finset G.edgeSet ↦ s.sum x) (G.edge_univ_eq_of_fintype a b)

/-- Summing the incidence weights over all vertices counts each edge twice. -/
lemma sum_incidence_eq_two_mul_sum_edges (x : G.edgeSet → ℝ) :
    ∑ v : V, (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x =
      2 * ∑ e, x e := by
  have hInduced : G.inducedEdgeCoordFinset Set.univ = Finset.univ := by
    ext e
    simp [mem_inducedEdgeFinset_endpoints_iff]
  have hCut : G.cutEdgeFinset Set.univ = ∅ := by
    ext e
    simp [mem_cutEdgeFinset_iff]
  simpa [hInduced, hCut] using G.sum_incidence_eq_two_mul_induced_add_cut Set.univ x

/-- If the total edge weight is half the vertex count and each incident sum is at least one,
then every incident sum equals one. -/
lemma incidence_eq_one_of_total_and_lower_bounds {x : G.edgeSet → ℝ}
    (hsum : ∑ e, x e = (Fintype.card V : ℝ) / 2)
    (hlb : ∀ v : V,
      1 ≤ (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x) :
    ∀ v : V,
      (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x = 1 := by
  classical
  let degsum : V → ℝ := fun v ↦
    (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x
  have htotal : ∑ v : V, degsum v = (Fintype.card V : ℝ) := by
    -- The weighted handshaking identity converts the global edge sum into the total incidence sum.
    calc
      ∑ v : V, degsum v = 2 * ∑ e, x e := sum_incidence_eq_two_mul_sum_edges (G := G) x
      _ = 2 * ((Fintype.card V : ℝ) / 2) := by rw [hsum]
      _ = (Fintype.card V : ℝ) := by ring
  have hsub_nonneg : ∀ v : V, 0 ≤ degsum v - 1 := by
    intro v
    linarith [hlb v]
  have hsum_zero : ∑ v : V, (degsum v - 1) = 0 := by
    -- Subtracting the all-ones vector leaves a nonnegative vector with total sum zero.
    calc
      ∑ v : V, (degsum v - 1) = (∑ v : V, degsum v) - ∑ v : V, (1 : ℝ) := by
        rw [Finset.sum_sub_distrib]
      _ = (Fintype.card V : ℝ) - ∑ v : V, (1 : ℝ) := by rw [htotal]
      _ = 0 := by simp
  have hzero : ∀ v : V, degsum v - 1 = 0 := by
    intro v
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _hi ↦ hsub_nonneg i)).1 hsum_zero v
      (Finset.mem_univ v)
  intro v
  linarith [hzero v]

/-- Filtering the ambient edge coordinates to the edges incident to `v` gives a finset
of cardinality equal to the degree of `v`. -/
lemma card_incident_edge_filter_eq_degree [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)).card = G.degree v := by
  classical
  let incidentEquiv : {e : G.edgeSet // v ∈ (e : Sym2 V)} ≃ G.incidenceSet v :=
    { toFun := fun e ↦ ⟨e.1, ⟨e.1.2, e.2⟩⟩
      invFun := fun e ↦ ⟨⟨e.1, e.2.1⟩, e.2.2⟩
      left_inv := fun e ↦ by cases e; rfl
      right_inv := fun e ↦ by cases e; rfl }
  -- Reinterpret the filtered finset as the subtype of incident edge-coordinates.
  calc
    (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)).card
        = Fintype.card {e : G.edgeSet // v ∈ (e : Sym2 V)} := by
            symm
            exact Fintype.card_subtype (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V))
    _ = Fintype.card (G.incidenceSet v) := Fintype.card_congr incidentEquiv
    _ = G.degree v := G.card_incidenceSet_eq_degree v

omit [Fintype V] in
/-- Among two distinct vertices, the number in `S` is two, one, or zero according to their membership. -/
private lemma pair_filter_card_of_ne_nat (a b : V) (hab : a ≠ b) (S : Set V) :
    ((({a, b} : Finset V).filter fun v ↦ v ∈ S).card : ℕ) =
      if a ∈ S ∧ b ∈ S then 2 else if a ∈ S ∨ b ∈ S then 1 else 0 := by
  classical
  -- Compute the filtered pair directly by the four endpoint-membership cases.
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · have hfilter :
          ({a, b} : Finset V).filter (fun v ↦ v ∈ S) = {a, b} := by
        -- When both endpoints lie in `S`, the filter keeps the whole pair.
        ext v
        constructor
        · intro hv
          exact (Finset.mem_filter.mp hv).1
        · intro hv
          refine Finset.mem_filter.mpr ⟨hv, ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · simpa [ha]
          · rw [Finset.mem_singleton.mp hv']
            simpa [hb]
      rw [hfilter]
      simp [ha, hb, hab]
    · have hfilter :
          ({a, b} : Finset V).filter (fun v ↦ v ∈ S) = {a} := by
        -- When only `a` lies in `S`, the filter keeps exactly `{a}`.
        ext v
        constructor
        · intro hv
          rcases Finset.mem_filter.mp hv with ⟨hv, hvS⟩
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · simp
          · exfalso
            rw [Finset.mem_singleton.mp hv'] at hvS
            exact hb hvS
        · intro hv
          rcases Finset.mem_singleton.mp hv with rfl
          exact Finset.mem_filter.mpr ⟨by simp, ha⟩
      rw [hfilter]
      simp [ha, hb]
  · by_cases hb : b ∈ S
    · have hfilter :
          ({a, b} : Finset V).filter (fun v ↦ v ∈ S) = {b} := by
        -- When only `b` lies in `S`, the filter keeps exactly `{b}`.
        ext v
        constructor
        · intro hv
          rcases Finset.mem_filter.mp hv with ⟨hv, hvS⟩
          rcases Finset.mem_insert.mp hv with hv' | hv'
          · exfalso
            exact ha (hv' ▸ hvS)
          · have hvb : v = b := by simpa using hv'
            subst hvb
            simp
        · intro hv
          rcases Finset.mem_singleton.mp hv with rfl
          exact Finset.mem_filter.mpr ⟨by simp, hb⟩
      rw [hfilter]
      simp [ha, hb]
    · have hfilter :
          ({a, b} : Finset V).filter (fun v ↦ v ∈ S) = ∅ := by
        -- When neither endpoint lies in `S`, the filtered endpoint set is empty.
        ext v
        constructor
        · intro hv
          rcases Finset.mem_filter.mp hv with ⟨hv, hvS⟩
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact (ha hvS).elim
          · exact (hb (by rw [Finset.mem_singleton.mp hv'] at hvS; exact hvS)).elim
        · intro hv
          exact False.elim (Finset.notMem_empty v hv)
      rw [hfilter]
      simp [ha, hb]

/-- An edge has two endpoints in `S` if it is internal, one if it crosses the cut, and zero
if it misses `S`. -/
private lemma endpoint_count_eq_two_or_one_or_zero (S : Set V) (e : G.edgeSet) :
    ((e : Sym2 V).toFinset.filter fun v : V ↦ v ∈ S).card =
      if e ∈ (G.inducedEdgeCoordFinset S) then 2 else if e ∈ (G.cutEdgeFinset S) then 1 else 0 := by
  classical
  have hout_ne : e.1.out.1 ≠ e.1.out.2 := by
    -- Edge coordinates of `G` are non-diagonal, so their canonical endpoints are distinct.
    intro hout_eq
    have hdiag : e.1.IsDiag := by
      rw [← e.1.out_eq, Sym2.mk_isDiag_iff]
      exact hout_eq
    exact (G.not_isDiag_of_mem_edgeSet e.2) hdiag
  rw [edge_toFinset_eq_pair (G := G) e]
  rw [pair_filter_card_of_ne_nat (a := (e : Sym2 V).out.1) (b := (e : Sym2 V).out.2)
    (by simpa using hout_ne) (S := S)]
  by_cases hfst : e.1.out.1 ∈ S <;> by_cases hsnd : e.1.out.2 ∈ S <;>
    simp [mem_inducedEdgeFinset_endpoints_iff, mem_cutEdgeFinset_endpoints_iff, hfst, hsnd]

/-- Summing degrees on a vertex subset counts each internal edge twice and each cut edge once. -/
lemma sum_degrees_eq_two_mul_induced_add_cut [DecidableRel G.Adj] (S : Set V) :
    Finset.sum S.toFinset (fun v ↦ G.degree v) = 2 * (G.inducedEdgeCoordFinset S).card + (G.cutEdgeFinset S).card := by
  classical
  calc
    Finset.sum S.toFinset (fun v ↦ G.degree v)
        = Finset.sum S.toFinset
            (fun v ↦ (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)).card) := by
            -- Rewrite each degree as the number of incident edge-coordinates.
            refine Finset.sum_congr rfl ?_
            intro v hv
            symm
            exact card_incident_edge_filter_eq_degree (G := G) v
    _ = Finset.sum S.toFinset
          (fun v ↦ Finset.sum Finset.univ fun e : G.edgeSet ↦ if v ∈ (e : Sym2 V) then 1 else 0) := by
          -- Expand each filtered cardinality as a sum of endpoint indicators.
          refine Finset.sum_congr rfl ?_
          intro v hv
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = Finset.sum Finset.univ
          (fun e : G.edgeSet ↦ Finset.sum S.toFinset fun v ↦ if v ∈ (e : Sym2 V) then 1 else 0) := by
          -- Commute the vertex-edge double sum so we can count each edge once.
          rw [Finset.sum_comm]
    _ = Finset.sum Finset.univ
          (fun e : G.edgeSet ↦ ((e : Sym2 V).toFinset.filter fun v : V ↦ v ∈ S).card) := by
          -- For a fixed edge, the surviving vertex indicators are exactly its endpoints lying in `S`.
          refine Finset.sum_congr rfl ?_
          intro e he
          calc
            Finset.sum S.toFinset (fun v ↦ if v ∈ (e : Sym2 V) then 1 else 0)
                = (S.toFinset.filter fun v : V ↦ v ∈ (e : Sym2 V)).card := by
                    rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
            _ = ((e : Sym2 V).toFinset.filter fun v : V ↦ v ∈ S).card := by
                  rw [G.edge_filter_eq_endpoint_filter S.toFinset e]
                  simp
    _ = Finset.sum Finset.univ
          (fun e : G.edgeSet ↦ if e ∈ (G.inducedEdgeCoordFinset S) then 2 else if e ∈ (G.cutEdgeFinset S) then 1 else 0) := by
          -- The endpoint-count lemma classifies each edge by inside/cut/outside.
          refine Finset.sum_congr rfl ?_
          intro e he
          exact endpoint_count_eq_two_or_one_or_zero (G := G) S e
    _ = Finset.sum Finset.univ
          (fun e : G.edgeSet ↦ (if e ∈ (G.inducedEdgeCoordFinset S) then 2 else 0) + (if e ∈ (G.cutEdgeFinset S) then 1 else 0)) := by
          -- Internal and cut edges are disjoint, so the nested `if` splits into two indicators.
          refine Finset.sum_congr rfl ?_
          intro e he
          by_cases hind : e ∈ (G.inducedEdgeCoordFinset S)
          · have hnotCut : e ∉ (G.cutEdgeFinset S) :=
              not_mem_cutEdgeFinset_of_mem_inducedEdgeFinset (G := G) hind
            simp [hind, hnotCut]
          · by_cases hcut : e ∈ (G.cutEdgeFinset S)
            · simp [hind, hcut]
            · simp [hind, hcut]
    _ = Finset.sum Finset.univ (fun e : G.edgeSet ↦ if e ∈ (G.inducedEdgeCoordFinset S) then 2 else 0) +
          Finset.sum Finset.univ (fun e : G.edgeSet ↦ if e ∈ (G.cutEdgeFinset S) then 1 else 0) := by
            rw [Finset.sum_add_distrib]
    _ = 2 * (G.inducedEdgeCoordFinset S).card + (G.cutEdgeFinset S).card := by
          have hInduced :
              Finset.sum Finset.univ (fun e : G.edgeSet ↦ if e ∈ (G.inducedEdgeCoordFinset S) then 2 else 0) =
                2 * (G.inducedEdgeCoordFinset S).card := by
            have hfilterE :
                Finset.univ.filter (fun e : G.edgeSet ↦ e ∈ (G.inducedEdgeCoordFinset S)) = (G.inducedEdgeCoordFinset S) := by
              ext e
              simp
            calc
              Finset.sum Finset.univ (fun e : G.edgeSet ↦ if e ∈ (G.inducedEdgeCoordFinset S) then 2 else 0) =
                  Finset.sum (Finset.univ.filter fun e : G.edgeSet ↦ e ∈ (G.inducedEdgeCoordFinset S))
                    (fun _ : G.edgeSet ↦ (2 : ℕ)) := by
                rw [← Finset.sum_filter]
              _ = Finset.sum (G.inducedEdgeCoordFinset S) (fun _ : G.edgeSet ↦ (2 : ℕ)) := by
                rw [hfilterE]
              _ = (G.inducedEdgeCoordFinset S).card * 2 := by simp
              _ = 2 * (G.inducedEdgeCoordFinset S).card := by rw [Nat.mul_comm]
          have hCut :
              Finset.sum Finset.univ (fun e : G.edgeSet ↦ if e ∈ (G.cutEdgeFinset S) then 1 else 0) =
                (G.cutEdgeFinset S).card := by
            have hfilterCut :
                Finset.univ.filter (fun e : G.edgeSet ↦ e ∈ (G.cutEdgeFinset S)) = (G.cutEdgeFinset S) := by
              ext e
              simp
            calc
              Finset.sum Finset.univ (fun e : G.edgeSet ↦ if e ∈ (G.cutEdgeFinset S) then 1 else 0) =
                  Finset.sum (Finset.univ.filter fun e : G.edgeSet ↦ e ∈ (G.cutEdgeFinset S))
                    (fun _ : G.edgeSet ↦ (1 : ℕ)) := by
                rw [← Finset.sum_filter]
              _ = Finset.sum (G.cutEdgeFinset S) (fun _ : G.edgeSet ↦ (1 : ℕ)) := by
                rw [hfilterCut]
              _ = (G.cutEdgeFinset S).card := by simp
          simp [hInduced, hCut]

/-- The incidence-filter degree row
`∑_{e ∈ incidenceFinset(v)} x_e` is the same edge-coordinate sum as
`(incidentEdgeFinset G v).sum x`. -/
lemma incidenceFilter_sum_eq_incidentEdgeFinset_sum
    (x : G.edgeSet → ℝ) (v : V) :
    (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x =
      (incidentEdgeFinset G v).sum x := by
  -- First normalize the two index finsets themselves; the sum then follows by rewriting.
  have hfinset :
      (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v) =
        incidentEdgeFinset G v := by
    ext e
    simp [mem_incidentEdgeFinset_iff, SimpleGraph.edge_mem_incidenceSet_iff]
  rw [hfinset]

/-- The incident-edge sum used in the degree relaxation is exactly the
corresponding row of the edge-incidence matrix. -/
lemma incidentEdgeFinset_sum_eq_edgeIncMatrix_mulVec
    (x : G.edgeSet → ℝ) (v : V) :
    (incidentEdgeFinset G v).sum x = ((G.edgeIncMatrix ℝ).mulVec x) v :=
  ((G.edgeIncMatrix_mulVec_apply x v).trans
    (G.incidenceFilter_sum_eq_incidentEdgeFinset_sum x v)).symm

end SimpleGraph
