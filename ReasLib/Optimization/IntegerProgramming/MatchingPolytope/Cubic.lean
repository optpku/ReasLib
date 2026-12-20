/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.MatchingPolytope.Perfect
public import ReasLib.Combinatorics.SimpleGraph.Cubic
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Perfect matchings in bridgeless cubic graphs

In a finite bridgeless cubic graph, assigning weight one third to every edge
satisfies the degree equalities and odd-cut inequalities for the perfect
matching polytope. A convex decomposition of this point shows that every
edge belongs to some perfect matching and is omitted by at least two
distinct perfect matchings.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.12.
-/

public section

open scoped BigOperators Classical

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [Fintype V]

/-- Evaluating a weighted sum of edge vectors at one edge gives the weighted sum of
the values at that edge. -/
private lemma weighted_sum_apply {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → G.edgeSet → ℝ)
    {x : G.edgeSet → ℝ} (hx : ∑ i, w i • z i = x) (e : G.edgeSet) :
    ∑ i, w i * z i e = x e := by
  -- Apply the vector identity at the single coordinate `e`.
  simpa [Pi.smul_apply, smul_eq_mul] using congrFun hx e

/-- In a perfect matching, two matched edges incident to the same vertex
must coincide. -/
private lemma edge_eq_of_incident_in_perfectMatching {M : G.Subgraph} (hM : M.IsPerfectMatching)
    {e f : G.edgeSet} {u : V} (heM : e.1 ∈ M.edgeSet) (hfM : f.1 ∈ M.edgeSet)
    (hu_e : u ∈ (e : Sym2 V)) (hu_f : u ∈ (f : Sym2 V)) :
    e.1 = f.1 := by
  obtain ⟨w, huw, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp hM) u
  have hAdj_e : M.Adj u (Sym2.Mem.other hu_e) := by
    -- Rewrite the stored edge as `s(u, other)` to read it as an adjacency in the subgraph.
    exact Subgraph.mem_edgeSet.1 (by simpa [Sym2.other_spec hu_e] using heM)
  have hAdj_f : M.Adj u (Sym2.Mem.other hu_f) := by
    -- The same endpoint-rewrite turns the second incident edge into another matched neighbor.
    exact Subgraph.mem_edgeSet.1 (by simpa [Sym2.other_spec hu_f] using hfM)
  have he_other : Sym2.Mem.other hu_e = w := huniq _ hAdj_e
  have hf_other : Sym2.Mem.other hu_f = w := huniq _ hAdj_f
  -- Unique matched neighbors force the two edge coordinates to agree.
  calc
    e.1 = s(u, Sym2.Mem.other hu_e) := by symm; exact Sym2.other_spec hu_e
    _ = s(u, w) := by rw [he_other]
    _ = s(u, Sym2.Mem.other hu_f) := by rw [hf_other]
    _ = f.1 := Sym2.other_spec hu_f

/-- If a perfect matching omits an edge `e`, then at each endpoint of
`e` the matching uses a different incident edge. -/
private lemma exists_matched_edge_at_endpoint_of_absent_edge {M : G.Subgraph} (hM : M.IsPerfectMatching)
    {e : G.edgeSet} {u : V} (_hu : u ∈ (e : Sym2 V)) (heM : e.1 ∉ M.edgeSet) :
    ∃ f : G.edgeSet, f.1 ∈ M.edgeSet ∧ u ∈ (f : Sym2 V) ∧ f.1 ≠ e.1 := by
  obtain ⟨w, huw, -⟩ := (Subgraph.isPerfectMatching_iff.mp hM) u
  let f : G.edgeSet := ⟨s(u, w), M.adj_sub huw⟩
  refine ⟨f, Subgraph.mem_edgeSet.2 huw, ?_, ?_⟩
  · -- The constructed matching edge was chosen to be incident to the endpoint `u`.
    change u ∈ s(u, w)
    simp
  · -- If this were the same edge as `e`, then `e` would belong to the matching after all.
    intro hfe
    exact heM (hfe ▸ Subgraph.mem_edgeSet.2 huw)

/-- If the constant `1 / 3` point lies in the perfect matching
polytope, some perfect matching must contain any chosen edge. -/
lemma exists_perfectMatching_containing_of_one_third_mem
    (hconst : (fun _ : G.edgeSet ↦ (1 / 3 : ℝ)) ∈ perfectMatchingPolytope G)
    (e : G.edgeSet) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e.1 ∈ M.edgeSet := by
  classical
  rw [SimpleGraph.perfectMatchingPolytope, mem_convexHull_iff_exists_fintype] at hconst
  rcases hconst with ⟨ι, _, w, z, hw_nonneg, hw_sum, hz, hx⟩
  have hz' : ∀ i, ∃ M : G.Subgraph, M.IsPerfectMatching ∧ z i = M.edgeIncidenceVector ℝ := by
    intro i
    simpa using hz i
  choose M hMperf hVec using hz'
  have hcoord_e : ∑ i, w i * z i e = (1 / 3 : ℝ) := by
    -- Evaluate the barycentric equality at the coordinate of the chosen edge.
    simpa using weighted_sum_apply (G := G) w z hx e
  by_contra hnone
  have hz_zero : ∀ i, z i e = 0 := by
    intro i
    rw [hVec i]
    -- If every support perfect matching omits `e`, its incidence vector has zero `e`-coordinate.
    have he_absent : e.1 ∉ (M i).edgeSet := by
      intro he_mem
      exact hnone ⟨M i, hMperf i, he_mem⟩
    simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, he_absent]
  have hsum_zero : ∑ i, w i * z i e = 0 := by
    -- All summands vanish because all support matchings omit `e`.
    refine Finset.sum_eq_zero ?_
    intro i hi
    simp [hz_zero i]
  linarith

/-- If the constant `1 / 3` point lies in the perfect matching
polytope, every edge has two distinct avoiding perfect matchings. -/
lemma exists_two_perfectMatchings_avoiding_of_one_third_mem
    (hconst : (fun _ : G.edgeSet ↦ (1 / 3 : ℝ)) ∈ perfectMatchingPolytope G)
    (e : G.edgeSet) :
    ∃ M₁ M₂ : G.Subgraph,
      M₁.IsPerfectMatching ∧
        M₂.IsPerfectMatching ∧ M₁ ≠ M₂ ∧ e.1 ∉ M₁.edgeSet ∧ e.1 ∉ M₂.edgeSet := by
  classical
  rw [SimpleGraph.perfectMatchingPolytope, mem_convexHull_iff_exists_fintype] at hconst
  rcases hconst with ⟨ι, _, w, z, hw_nonneg, hw_sum, hz, hx⟩
  have hz' : ∀ i, ∃ M : G.Subgraph, M.IsPerfectMatching ∧ z i = M.edgeIncidenceVector ℝ := by
    intro i
    simpa using hz i
  choose M hMperf hVec using hz'
  have hcoord_e : ∑ i, w i * z i e = (1 / 3 : ℝ) := by
    -- The constant point has value `1 / 3` at every edge coordinate.
    simpa using weighted_sum_apply (G := G) w z hx e
  have hex_avoid : ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e.1 ∉ M.edgeSet := by
    by_contra hnone
    have hz_one : ∀ i, z i e = 1 := by
      intro i
      rw [hVec i]
      -- If no perfect matching avoids `e`, every support perfect matching contains it.
      have he_mem : e.1 ∈ (M i).edgeSet := by
        by_contra he_absent
        exact hnone ⟨M i, hMperf i, he_absent⟩
      simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, he_mem]
    have hsum_one : ∑ i, w i * z i e = 1 := by
      calc
        ∑ i, w i * z i e = ∑ i, w i := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp [hz_one i]
        _ = 1 := hw_sum
    linarith
  obtain ⟨M₀, hM₀perf, hM₀avoid⟩ := hex_avoid
  by_contra hnot
  have huniq_avoider :
      ∀ M : G.Subgraph, M.IsPerfectMatching → e.1 ∉ M.edgeSet → M = M₀ := by
    intro M hM havoid
    by_contra hneq
    exact hnot ⟨M₀, M, hM₀perf, hM, by simpa [ne_comm] using hneq, hM₀avoid, havoid⟩
  let u : V := e.1.out.1
  have hu : u ∈ (e : Sym2 V) := by
    -- Use one explicit endpoint of the edge `e`.
    simpa [u] using Sym2.out_fst_mem e.1
  obtain ⟨f, hfmem, huf, hfe_ne⟩ :=
    exists_matched_edge_at_endpoint_of_absent_edge (G := G) hM₀perf hu hM₀avoid
  have hcoord_f : ∑ i, w i * z i f = (1 / 3 : ℝ) := by
    -- The same constant point has value `1 / 3` at the auxiliary edge `f`.
    simpa using weighted_sum_apply (G := G) w z hx f
  have hpointwise :
      ∀ i, w i * z i f = w i - w i * z i e := by
    intro i
    by_cases he_mem : e.1 ∈ (M i).edgeSet
    · have hf_absent : f.1 ∉ (M i).edgeSet := by
        intro hf_mem
        exact hfe_ne
          (edge_eq_of_incident_in_perfectMatching (G := G) (M := M i) (hMperf i)
            he_mem hf_mem hu huf).symm
      rw [hVec i]
      -- A perfect matching containing `e` must omit the distinct edge `f` through the same vertex.
      simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, he_mem, hf_absent]
    · have hMi_eq : M i = M₀ := huniq_avoider (M i) (hMperf i) he_mem
      have hf_mem : f.1 ∈ (M i).edgeSet := by simpa [hMi_eq] using hfmem
      rw [hVec i]
      -- Any support perfect matching avoiding `e` is forced to be `M₀`, hence it contains `f`.
      simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, he_mem, hf_mem]
  have hsum_f : ∑ i, w i * z i f = (2 / 3 : ℝ) := by
    -- Summing the pointwise identity shows that the `f`-coordinate must be `2 / 3`.
    calc
      ∑ i, w i * z i f = ∑ i, (w i - w i * z i e) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact hpointwise i
      _ = ∑ i, w i - ∑ i, w i * z i e := by
        rw [Finset.sum_sub_distrib]
      _ = (1 : ℝ) - (1 / 3 : ℝ) := by rw [hw_sum, hcoord_e]
      _ = (2 / 3 : ℝ) := by norm_num
  linarith

section

variable [DecidableRel G.Adj]

/-- The constant `1 / 3` edge-vector satisfies the odd-cut,
nonnegativity, and total-edge-sum constraints of a bridgeless cubic graph. -/
lemma one_third_mem_oddCutSystem_of_bridgeless_cubic
    (hbridgeless : ∀ e : G.edgeSet, ¬ G.IsBridge e.1) (hcubic : G.IsRegularOfDegree 3) :
    (fun _ : G.edgeSet ↦ (1 / 3 : ℝ)) ∈ perfectMatchingOddCutSystem G := by
  refine (G.mem_perfectMatchingOddCutSystem_iff).2 ⟨?_, ?_, ?_⟩
  · intro e
    -- Every coordinate of the constant point is nonnegative.
    norm_num
  · have hcardEdges : 2 * Fintype.card G.edgeSet = 3 * Fintype.card V := by
      -- Reuse the cubic handshaking identity before solving the real-valued total-sum equation.
      exact two_mul_card_edges_eq_three_mul_card_vertices_of_cubic (G := G) hcubic
    have hcardEdgesReal : (2 : ℝ) * Fintype.card G.edgeSet = 3 * Fintype.card V := by
      exact_mod_cast hcardEdges
    -- Evaluate the constant edge-sum and solve the resulting linear identity over `ℝ`.
    have hsumConst :
        (∑ e : G.edgeSet, (1 / 3 : ℝ)) = (Fintype.card G.edgeSet : ℝ) * (1 / 3 : ℝ) := by
      simp
    rw [G.edge_sum_eq_of_fintype (fun _ ↦ (1 / 3 : ℝ)) _ (inferInstance : Fintype G.edgeSet),
      hsumConst]
    linarith
  · intro S hoddS
    have hcutGe :
        3 ≤ (G.cutEdgeFinset S).card :=
      odd_cut_card_ge_three_of_bridgeless_cubic (G := G) hbridgeless hcubic S hoddS
    have hcutGeReal : (3 : ℝ) ≤ (G.cutEdgeFinset S).card := by
      exact_mod_cast hcutGe
    have hsumCut :
        Finset.sum (G.cutEdgeFinset S) (fun _ : G.edgeSet ↦ (1 / 3 : ℝ)) =
          ((G.cutEdgeFinset S).card : ℝ) * (1 / 3 : ℝ) := by
      simp
    -- The odd-cut lower bound `|δ(S)| ≥ 3` certifies the constant `1 / 3` point.
    rw [hsumCut]
    nlinarith

/-- The constant `1 / 3` point belongs to the perfect matching
polytope of a bridgeless cubic graph. -/
lemma one_third_mem_perfectMatchingPolytope_of_bridgeless_cubic
    (hbridgeless : ∀ e : G.edgeSet, ¬ G.IsBridge e.1) (hcubic : G.IsRegularOfDegree 3) :
    (fun _ : G.edgeSet ↦ (1 / 3 : ℝ)) ∈ perfectMatchingPolytope G := by
  classical
  rw [perfectMatchingPolytope_eq_oddCutSystem (G := G)]
  exact one_third_mem_oddCutSystem_of_bridgeless_cubic (G := G)
    hbridgeless hcubic

/-- In a finite bridgeless cubic graph, every edge belongs to some
perfect matching. -/
theorem exists_perfectMatching_containing_edge_of_bridgeless_cubic
    (hbridgeless : ∀ e : G.edgeSet, ¬ G.IsBridge e.1) (hcubic : G.IsRegularOfDegree 3)
    (e : G.edgeSet) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e.1 ∈ M.edgeSet := by
  classical
  -- Use the constant `1 / 3` point and then read off the `e`-coordinate in a convex decomposition.
  exact exists_perfectMatching_containing_of_one_third_mem (G := G)
    (one_third_mem_perfectMatchingPolytope_of_bridgeless_cubic (G := G)
      hbridgeless hcubic) e

/-- In a finite bridgeless cubic graph, every edge is omitted by two
distinct perfect matchings. -/
theorem exists_two_perfectMatchings_avoiding_of_bridgeless_cubic
    (hbridgeless : ∀ e : G.edgeSet, ¬ G.IsBridge e.1) (hcubic : G.IsRegularOfDegree 3)
    (e : G.edgeSet) :
    ∃ M₁ M₂ : G.Subgraph,
      M₁.IsPerfectMatching ∧
        M₂.IsPerfectMatching ∧ M₁ ≠ M₂ ∧ e.1 ∉ M₁.edgeSet ∧ e.1 ∉ M₂.edgeSet := by
  classical
  -- Apply the distinct-avoider result to the constant `1 / 3` point.
  exact exists_two_perfectMatchings_avoiding_of_one_third_mem
    (G := G)
    (one_third_mem_perfectMatchingPolytope_of_bridgeless_cubic (G := G)
      hbridgeless hcubic) e

end

end SimpleGraph
