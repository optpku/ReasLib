/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.MatchingPolytope
public import ReasLib.Combinatorics.SimpleGraph.IncidenceSums
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Linear constraints for matchings

The matching constraints require nonnegative edge weights, incident weight at
most one at each vertex, and an upper bound of `(|U| - 1) / 2` on the weight
inside each odd vertex set `U`. Their feasible set is compact and convex, and
its integral points are matching incidence vectors.

For perfect matchings, the constraints require incident weight one at each
vertex and weight at least one across every odd cut. The odd-cut bounds allow
the degree equations to be replaced by a single total-weight equation.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 4.4 and 4.12.
-/

public section

noncomputable section

open scoped BigOperators Classical Matrix

namespace SimpleGraph

universe u

variable {V : Type u} (G : SimpleGraph V) [Fintype V]

/-- The degree/odd-set description of the matching polytope of `G`. -/
@[expose] def matchingConstraintSet : Set (G.edgeSet → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧
      (∀ v : V,
        (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x ≤ 1) ∧
      ∀ U : Set V, Odd U.ncard → (G.inducedEdgeCoordFinset U).sum x ≤ ((U.ncard : ℝ) - 1) / 2}

/-- A point belongs to `matchingConstraintSet G` exactly when it satisfies the nonnegativity,
degree, and odd-set inequalities. -/
theorem mem_matchingConstraintSet_iff {x : G.edgeSet → ℝ} :
    x ∈ matchingConstraintSet G ↔
      (∀ e, 0 ≤ x e) ∧
      (∀ v : V,
        (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x ≤ 1) ∧
      (∀ U : Set V, Odd U.ncard → (G.inducedEdgeCoordFinset U).sum x ≤ ((U.ncard : ℝ) - 1) / 2) := Iff.rfl

/-- The degree/odd-cut description of the perfect matching polytope of `G`. -/
@[expose] def perfectMatchingConstraintSet : Set (G.edgeSet → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧
      (∀ v : V,
        (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x = 1) ∧
      ∀ S : Set V, Odd S.ncard → 1 ≤ (G.cutEdgeFinset S).sum x}

/-- A point belongs to `perfectMatchingConstraintSet G` exactly when it satisfies the
nonnegativity inequalities, the degree equations, and the odd-cut inequalities. -/
theorem mem_perfectMatchingConstraintSet_iff {x : G.edgeSet → ℝ} :
    x ∈ perfectMatchingConstraintSet G ↔
      (∀ e, 0 ≤ x e) ∧
      (∀ v : V,
        (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x = 1) ∧
      (∀ S : Set V, Odd S.ncard → 1 ≤ (G.cutEdgeFinset S).sum x) := Iff.rfl

/-- The nonnegative real edge weights with total weight half the vertex count and cut weight
at least one across every odd vertex set. -/
@[expose] def perfectMatchingOddCutSystem : Set (G.edgeSet → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧
      (∑ e, x e = (Fintype.card V : ℝ) / 2) ∧
      ∀ S : Set V, Odd S.ncard → 1 ≤ (G.cutEdgeFinset S).sum x}

/-- Membership in the total-weight odd-cut system is nonnegativity, the total weight equation,
and the lower bound of one on each odd cut. -/
theorem mem_perfectMatchingOddCutSystem_iff {x : G.edgeSet → ℝ} :
    x ∈ perfectMatchingOddCutSystem G ↔
      (∀ e, 0 ≤ x e) ∧
      (∑ e, x e = (Fintype.card V : ℝ) / 2) ∧
      (∀ S : Set V, Odd S.ncard → 1 ≤ (G.cutEdgeFinset S).sum x) := Iff.rfl

/-- A feasible edge vector for the perfect matching constraints has incidence sum one
at each vertex. -/
private lemma incidence_sum_eq_one_of_mem_perfectMatchingConstraintSet {x : G.edgeSet → ℝ}
    (hx : x ∈ perfectMatchingConstraintSet G) (v : V) :
    (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x = 1 :=
  ((G.mem_perfectMatchingConstraintSet_iff).1 hx).2.1 v

/-- The degree-one equations imply the total edge weight equation by weighted handshaking. -/
lemma mem_oddCutSystem_of_mem_perfectConstraints {x : G.edgeSet → ℝ}
    (hx : x ∈ perfectMatchingConstraintSet G) : x ∈ perfectMatchingOddCutSystem G := by
  obtain ⟨hnonneg, -, hcut⟩ := (G.mem_perfectMatchingConstraintSet_iff).1 hx
  refine (G.mem_perfectMatchingOddCutSystem_iff).2 ⟨hnonneg, ?_, hcut⟩
  have htotal : 2 * ∑ e, x e = (Fintype.card V : ℝ) := by
    rw [← G.sum_incidence_eq_two_mul_sum_edges x]
    calc
      _ = ∑ _v : V, (1 : ℝ) :=
        Finset.sum_congr rfl fun v _ ↦ incidence_sum_eq_one_of_mem_perfectMatchingConstraintSet G hx v
      _ = (Fintype.card V : ℝ) := by simp
  linarith

/-- Singleton odd cuts and the total edge weight equation force the degree-one equations. -/
lemma mem_perfectConstraints_of_mem_oddCutSystem {x : G.edgeSet → ℝ}
    (hx : x ∈ perfectMatchingOddCutSystem G) : x ∈ perfectMatchingConstraintSet G := by
  obtain ⟨hnonneg, htotal, hcut⟩ := (G.mem_perfectMatchingOddCutSystem_iff).1 hx
  refine (G.mem_perfectMatchingConstraintSet_iff).2 ⟨hnonneg, ?_, hcut⟩
  apply G.incidence_eq_one_of_total_and_lower_bounds htotal
  intro v
  simpa [G.cutEdgeFinset_singleton_eq_incidence_filter v] using hcut ({v} : Set V) (by simp)

/-- For nonnegative edge weights satisfying every odd-cut bound, the degree-one equations
are equivalent to total edge weight equal to half the vertex count. -/
theorem perfectMatchingConstraintSet_eq_oddCutSystem :
    perfectMatchingConstraintSet G = perfectMatchingOddCutSystem G := by
  ext x
  exact ⟨G.mem_oddCutSystem_of_mem_perfectConstraints, G.mem_perfectConstraints_of_mem_oddCutSystem⟩

/-- The degree-one and total-weight presentations have the same feasible edge vectors. -/
lemma mem_perfectMatchingConstraintSet_iff_mem_oddCutSystem {x : G.edgeSet → ℝ} :
    x ∈ perfectMatchingConstraintSet G ↔ x ∈ perfectMatchingOddCutSystem G := by
  rw [G.perfectMatchingConstraintSet_eq_oddCutSystem]

/-- Every odd cut contains at least one edge of a perfect matching. -/
lemma Subgraph.IsPerfectMatching.one_le_cutSum {M : G.Subgraph} (hM : M.IsPerfectMatching)
    {S : Set V} (hS : Odd S.ncard) :
    1 ≤ (G.cutEdgeFinset S).sum (M.edgeIncidenceVector ℝ) := by
  classical
  by_contra hcut
  have hcut_lt : (G.cutEdgeFinset S).sum (M.edgeIncidenceVector ℝ) < 1 := by
    linarith
  have hno_cut :
      ∀ {e : G.edgeSet}, e.1 ∈ M.edgeSet → e ∉ (G.cutEdgeFinset S) := by
    intro e heM heCut
    -- A cut edge of the perfect matching already forces the cut sum to be at least `1`.
    have hsum_ge :
        1 ≤ (G.cutEdgeFinset S).sum (M.edgeIncidenceVector ℝ) := by
      calc
        1 = M.edgeIncidenceVector ℝ e := by
              simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, heM]
        _ ≤ (G.cutEdgeFinset S).sum (M.edgeIncidenceVector ℝ) := by
              exact Finset.single_le_sum
                (fun e' _ ↦ Subgraph.edgeIncidenceVector_nonneg (G := G) M e') heCut
    linarith
  have hinduced_match : (M.induce S).IsMatching := by
    intro v hv
    have hvS : v ∈ S := by
      simpa [Subgraph.induce_verts, hM.2.verts_eq_univ] using hv
    obtain ⟨w, hvw, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp hM) v
    have hwS : w ∈ S := by
      by_contra hwS
      let e : G.edgeSet := ⟨s(v, w), M.adj_sub hvw⟩
      have heCut : e ∈ (G.cutEdgeFinset S) := by
        exact (SimpleGraph.mem_cutEdgeFinset_iff (G := G)).2 ⟨v, hvS, w, hwS, rfl⟩
      have heM : e.1 ∈ M.edgeSet := Subgraph.mem_edgeSet.2 hvw
      exact hno_cut heM heCut
    -- Once no matching edge crosses the cut, the matched neighbor stays inside `S`.
    refine ⟨w, ?_, ?_⟩
    · exact ⟨hvS, hwS, hvw⟩
    · intro x hx
      exact huniq x hx.2.2
  have hEven : Even S.ncard := by
    -- The induced matching covers exactly the odd-set vertices, so the odd set has even size.
    simpa [Subgraph.induce_verts, hM.2.verts_eq_univ, Set.inter_univ,
      Set.ncard_eq_toFinset_card'] using
      @Subgraph.IsMatching.even_card _ _ _ (Fintype.ofFinite _) hinduced_match
  exact (Nat.not_even_iff_odd.mpr hS) hEven

/-- Every perfect-matching incidence vector satisfies the degree and odd-cut constraints. -/
lemma Subgraph.IsPerfectMatching.edgeIncidenceVector_mem_constraints {M : G.Subgraph}
    (hM : M.IsPerfectMatching) :
    M.edgeIncidenceVector ℝ ∈ perfectMatchingConstraintSet G := by
  rw [SimpleGraph.mem_perfectMatchingConstraintSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact Subgraph.edgeIncidenceVector_nonneg (G := G) M
  · intro v
    -- Perfect matchings contribute one incident edge at each vertex.
    exact Subgraph.IsPerfectMatching.edgeIncidenceSum_eq_one G hM v
  · intro S hS
    -- Every odd cut of a perfect matching is hit by at least one matching edge.
    exact Subgraph.IsPerfectMatching.one_le_cutSum (G := G) hM hS

/-- The set of nonnegative edge weights satisfying the degree equations and odd-cut
inequalities is convex. -/
lemma convex_perfectMatchingConstraintSet :
    Convex ℝ (perfectMatchingConstraintSet G) := by
  intro x hx y hy a b ha hb hab
  rcases (SimpleGraph.mem_perfectMatchingConstraintSet_iff (G := G) (x := x)).1 hx with
    ⟨hx_nonneg, hx_deg, hx_cut⟩
  rcases (SimpleGraph.mem_perfectMatchingConstraintSet_iff (G := G) (x := y)).1 hy with
    ⟨hy_nonneg, hy_deg, hy_cut⟩
  refine (SimpleGraph.mem_perfectMatchingConstraintSet_iff (G := G) (x := a • x + b • y)).2 ?_
  refine ⟨?_, ?_, ?_⟩
  · intro e
    -- Nonnegativity is preserved coordinatewise under convex combinations.
    have hcoord : (a • x + b • y) e = a * x e + b * y e := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hcoord]
    nlinarith [hx_nonneg e, hy_nonneg e, ha, hb]
  · intro v
    -- The degree equations are affine, so the convex combination still sums to `1`.
    calc
      (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum (a • x + b • y)
          = a *
              (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x +
            b *
              (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum y := by
                simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
                  Finset.sum_add_distrib]
      _ = a * 1 + b * 1 := by rw [hx_deg v, hy_deg v]
      _ = 1 := by nlinarith
  · intro S hS
    -- Odd-cut lower bounds are preserved because the coefficients are nonnegative and sum to `1`.
    calc
      1 = a * 1 + b * 1 := by nlinarith
      _ ≤ a * (G.cutEdgeFinset S).sum x + b * (G.cutEdgeFinset S).sum y := by
            nlinarith [hx_cut S hS, hy_cut S hS, ha, hb]
      _ = (G.cutEdgeFinset S).sum (a • x + b • y) := by
            simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
              Finset.sum_add_distrib]

/-- Evaluating a finite weighted sum of edge vectors at one edge turns
the vector identity into the corresponding scalar identity. -/
private lemma weighted_sum_apply
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → G.edgeSet → ℝ)
    {x : G.edgeSet → ℝ} (hx : ∑ i, w i • z i = x) (e : G.edgeSet) :
    ∑ i, w i * z i e = x e := by
  -- Apply the vector identity at the chosen edge coordinate.
  simpa [Pi.smul_apply, smul_eq_mul] using congrFun hx e

/-- In a weighted average of numbers in `[0,1]` with total weight `1`,
every positive-weight support term must already equal `1` if the average is `1`. -/
private lemma eq_one_of_weightedAverage_eq_one
    {ι : Type*} [Fintype ι] {w a : ι → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (ha_le_one : ∀ i, a i ≤ 1)
    (hw_sum : ∑ i, w i = 1)
    (havg : ∑ i, w i * a i = 1) :
    ∀ i, w i ≠ 0 → a i = 1 := by
  have hterm_nonneg : ∀ i, 0 ≤ w i * (1 - a i) := by
    intro i
    exact mul_nonneg (hw_nonneg i) (sub_nonneg.mpr (ha_le_one i))
  have hterm_sum : ∑ i, w i * (1 - a i) = 0 := by
    calc
      ∑ i, w i * (1 - a i) = ∑ i, (w i - w i * a i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        ring
      _ = (∑ i, w i) - ∑ i, w i * a i := by
            rw [Finset.sum_sub_distrib]
      _ = 0 := by
            nlinarith [hw_sum, havg]
  have hzero : ∀ i, w i * (1 - a i) = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _hj ↦ hterm_nonneg j)).1 hterm_sum i
      (Finset.mem_univ i)
  intro i hwi
  have hwi_pos : 0 < w i := lt_of_le_of_ne (hw_nonneg i) (Ne.symm hwi)
  have hslack_nonneg : 0 ≤ 1 - a i := sub_nonneg.mpr (ha_le_one i)
  have hslack_zero : 1 - a i = 0 := by
    nlinarith [hzero i, hwi_pos, hslack_nonneg]
  nlinarith [hslack_zero]

/-- A positive-weight support matching in a convex decomposition of a
point of `perfectMatchingConstraintSet G` is already perfect. -/
private lemma supportMatching_isPerfect_of_convexCombination_degree_one
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (M : ι → G.Subgraph) {x : G.edgeSet → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1)
    (hMatch : ∀ i, (M i).IsMatching)
    (hx : ∑ i, w i • (M i).edgeIncidenceVector ℝ = x)
    (hxPerfect : x ∈ perfectMatchingConstraintSet G) :
    ∀ i, w i ≠ 0 → (M i).IsPerfectMatching := by
  rcases (SimpleGraph.mem_perfectMatchingConstraintSet_iff (G := G) (x := x)).1 hxPerfect with
    ⟨-, hx_deg, -⟩
  intro i hwi
  refine ⟨hMatch i, ?_⟩
  intro v
  let I : Finset G.edgeSet :=
    Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v
  have hterm :
      ∀ j, w j * I.sum ((M j).edgeIncidenceVector ℝ) =
        Finset.sum I (fun e ↦ w j * (M j).edgeIncidenceVector ℝ e) := by
    intro j
    rw [Finset.mul_sum]
  have havg :
      ∑ j, w j * I.sum ((M j).edgeIncidenceVector ℝ) = 1 := by
    -- Evaluate the barycenter identity through the vertex-incidence functional at `v`.
    calc
      ∑ j, w j * I.sum ((M j).edgeIncidenceVector ℝ) =
          ∑ j, Finset.sum I (fun e ↦ w j * (M j).edgeIncidenceVector ℝ e) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              exact hterm j
      _ = Finset.sum I (fun e ↦ ∑ j, w j * (M j).edgeIncidenceVector ℝ e) := by
            rw [Finset.sum_comm]
      _ = Finset.sum I x := by
            refine Finset.sum_congr rfl ?_
            intro e he
            simpa using
              weighted_sum_apply (G := G) w (fun j ↦ (M j).edgeIncidenceVector ℝ) hx e
      _ = 1 := by
            simpa [I] using hx_deg v
  have hle :
      ∀ j, I.sum ((M j).edgeIncidenceVector ℝ) ≤ 1 := by
    intro j
    simpa [I] using Subgraph.IsMatching.edgeIncidenceSum_le_one (G := G) (hMatch j) v
  have hi_sum_eq_one :
      I.sum ((M i).edgeIncidenceVector ℝ) = 1 :=
    eq_one_of_weightedAverage_eq_one hw_nonneg hle hw_sum havg i hwi
  by_contra hv
  have hi_sum_eq_zero :
      I.sum ((M i).edgeIncidenceVector ℝ) = 0 := by
    simpa [I] using Subgraph.edgeIncidenceSum_eq_zero_of_notMem_verts (G := G) (M := M i) hv
  linarith

/-- Any point that is simultaneously in the matching polytope and the
perfect-matching constraint system already lies in the perfect matching polytope. -/
lemma mem_perfectMatchingPolytope_of_mem_matching_and_constraints
    {x : G.edgeSet → ℝ}
    (hx_matchingPolytope : x ∈ matchingIncidencePolytope G)
    (hxPerfect : x ∈ perfectMatchingConstraintSet G) :
    x ∈ perfectMatchingPolytope G :=
  by
    rw [SimpleGraph.matchingIncidencePolytope, mem_convexHull_iff_exists_fintype] at hx_matchingPolytope
    rcases hx_matchingPolytope with ⟨ι, _, w, z, hw_nonneg, hw_sum, hz, hx_sum⟩
    have hz' : ∀ i, ∃ M : G.Subgraph, M.IsMatching ∧ z i = M.edgeIncidenceVector ℝ := by
      intro i
      simpa using hz i
    choose M hMatch hVec using hz'
    have hx_sum_match :
        ∑ i, w i • (M i).edgeIncidenceVector ℝ = x := by
      -- Rewrite the witness so the convex-combination generators are explicit matchings.
      calc
        ∑ i, w i • (M i).edgeIncidenceVector ℝ = ∑ i, w i • z i := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [hVec i]
        _ = x := hx_sum
    have hsupport_perfect :
        ∀ i, w i ≠ 0 → (M i).IsPerfectMatching :=
      supportMatching_isPerfect_of_convexCombination_degree_one (G := G) w M
        hw_nonneg hw_sum hMatch hx_sum_match hxPerfect
    have hweight_nonzero : ∑ i, w i ≠ 0 := by
      rw [hw_sum]
      norm_num
    obtain ⟨i₀, -, hi₀_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hweight_nonzero
    have hM₀_perfect : (M i₀).IsPerfectMatching := hsupport_perfect i₀ hi₀_nonzero
    let zPerfect : ι → G.edgeSet → ℝ :=
      fun i ↦ if hwi : w i = 0 then (M i₀).edgeIncidenceVector ℝ else z i
    have hzPerfect :
        ∀ i, ∃ N : G.Subgraph, N.IsPerfectMatching ∧ zPerfect i = N.edgeIncidenceVector ℝ := by
      intro i
      by_cases hwi : w i = 0
      · exact ⟨M i₀, hM₀_perfect, by simp [zPerfect, hwi]⟩
      · exact ⟨M i, hsupport_perfect i hwi, by simp [zPerfect, hwi, hVec i]⟩
    have hx_sum_perfect : ∑ i, w i • zPerfect i = x := by
      -- Zero-weight terms can be replaced by any perfect-matching generator without moving the
      -- barycenter.
      calc
        ∑ i, w i • zPerfect i = ∑ i, w i • z i := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          by_cases hwi : w i = 0
          · ext e
            simp [zPerfect, hwi]
          · ext e
            simp [zPerfect, hwi]
        _ = x := hx_sum
    rw [SimpleGraph.perfectMatchingPolytope, mem_convexHull_iff_exists_fintype]
    refine ⟨ι, inferInstance, w, zPerfect, hw_nonneg, hw_sum, ?_, hx_sum_perfect⟩
    intro i
    rcases hzPerfect i with ⟨N, hN, hzN⟩
    exact ⟨N, hN, hzN⟩

/-- Membership in `matchingConstraintSet G` already contains the
incident-edge upper bound at each vertex. -/
lemma incidentSum_le_one_of_mem_matchingConstraintSet
    {x : G.edgeSet → ℝ} (hx : x ∈ matchingConstraintSet G) (v : V) :
    (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x ≤ 1 := by
  -- This is the degree-inequality component of the constraint owner.
  exact (SimpleGraph.mem_matchingConstraintSet_iff (G := G) (x := x)).1 hx |>.2.1 v

/-- Every feasible edge coordinate of `matchingConstraintSet G` is at
most `1`. -/
lemma edge_le_one_of_mem_matchingConstraintSet
    {x : G.edgeSet → ℝ} (hx : x ∈ matchingConstraintSet G) (e : G.edgeSet) :
    x e ≤ 1 := by
  rcases (SimpleGraph.mem_matchingConstraintSet_iff (G := G) (x := x)).1 hx with
    ⟨hx_nonneg, -, -⟩
  let I : Finset G.edgeSet :=
    Finset.univ.filter fun f : G.edgeSet ↦ (f : Sym2 V) ∈ G.incidenceFinset e.1.out.1
  have heI : e ∈ I := by
    simp [I, SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff,
      Sym2.out_fst_mem]
  have hsingle : x e ≤ I.sum x := by
    exact Finset.single_le_sum (fun f _ ↦ hx_nonneg f) heI
  have hsum_le : I.sum x ≤ 1 := by
    simpa [I] using incidentSum_le_one_of_mem_matchingConstraintSet (G := G) hx e.1.out.1
  exact hsingle.trans hsum_le

/-- Summing degree-one equations over a finite vertex set produces the
cardinality of that set. -/
private lemma incidenceSum_eq_card_of_eq_one {x : G.edgeSet → ℝ}
    (hx_deg : ∀ v : V,
      (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x = 1)
    (S : Set V) :
    Finset.sum S.toFinite.toFinset
      (fun v ↦
        (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x) =
      (S.ncard : ℝ) := by
  -- Replace each incidence sum by `1` and evaluate the resulting constant finite sum.
  calc
    Finset.sum S.toFinite.toFinset
        (fun v ↦
          (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x) =
        Finset.sum S.toFinite.toFinset (fun _ : V ↦ (1 : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro v hv
          exact hx_deg v
    _ = (S.toFinite.toFinset.card : ℝ) := by
          simp
    _ = (S.ncard : ℝ) := by
          have hcard : S.toFinite.toFinset.card = S.ncard := by
            simpa [Set.toFinite_toFinset] using (Set.ncard_eq_toFinset_card' S).symm
          exact_mod_cast hcard

/-- A feasible matching vector with incident weight one at each vertex satisfies
the perfect matching constraints. -/
lemma mem_perfectMatchingConstraintSet_of_degree_one
    {x : G.edgeSet → ℝ}
    (hxMatch : x ∈ matchingConstraintSet G)
    (hx_deg : ∀ v : V,
      (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x = 1) :
    x ∈ perfectMatchingConstraintSet G := by
  rcases (SimpleGraph.mem_matchingConstraintSet_iff (G := G) (x := x)).1 hxMatch with
    ⟨hx_nonneg, -, hx_odd⟩
  rw [SimpleGraph.mem_perfectMatchingConstraintSet_iff]
  refine ⟨hx_nonneg, hx_deg, ?_⟩
  intro S hS
  -- Convert the matching odd-set upper bound into the perfect-matching odd-cut lower bound.
  have hdegreeSum :
      Finset.sum S.toFinite.toFinset
        (fun v ↦
          (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x) =
        (S.ncard : ℝ) :=
    incidenceSum_eq_card_of_eq_one (G := G) hx_deg S
  have hsplit :
      Finset.sum S.toFinite.toFinset
        (fun v ↦
          (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x) =
        2 * (G.inducedEdgeCoordFinset S).sum x + (G.cutEdgeFinset S).sum x := by
    simpa using sum_incidence_eq_two_mul_induced_add_cut (G := G) S x
  have hinduced : (G.inducedEdgeCoordFinset S).sum x ≤ ((S.ncard : ℝ) - 1) / 2 := hx_odd S hS
  linarith

/-- The incidence vector of a matching satisfies nonnegativity, the vertex-degree bounds,
and the induced-edge bounds on odd sets. -/
lemma Subgraph.IsMatching.edgeIncidenceVector_mem_constraints
    {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    M.edgeIncidenceVector ℝ ∈ matchingConstraintSet G := by
  rw [SimpleGraph.mem_matchingConstraintSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- Matching generators are coordinatewise `0/1`, hence nonnegative.
    exact Subgraph.edgeIncidenceVector_nonneg (G := G) M
  · intro v
    -- A matching contributes at most one incident edge at each vertex.
    exact Subgraph.IsMatching.edgeIncidenceSum_le_one (G := G) hM v
  · intro U hU
    -- Rewrite the induced-edge sum as an edge count, then use the degree decomposition.
    let m : ℕ := ((G.inducedEdgeCoordFinset U).filter fun e : G.edgeSet ↦ e.1 ∈ M.edgeSet).card
    have hsum_card :
        (G.inducedEdgeCoordFinset U).sum (M.edgeIncidenceVector ℝ) = (m : ℝ) := by
      classical
      change (∑ e ∈ G.inducedEdgeCoordFinset U, if e.1 ∈ M.edgeSet then (1 : ℝ) else 0) = _
      exact Finset.sum_boole (fun e : G.edgeSet ↦ e.1 ∈ M.edgeSet) (G.inducedEdgeCoordFinset U)
    have hdegree_le :
        Finset.sum U.toFinset
            (fun v ↦
              (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum
                (M.edgeIncidenceVector ℝ)) ≤ (U.ncard : ℝ) := by
      calc
        Finset.sum U.toFinset
            (fun v ↦
              (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum
                (M.edgeIncidenceVector ℝ)) ≤
            Finset.sum U.toFinset (fun _ ↦ (1 : ℝ)) := by
              refine Finset.sum_le_sum ?_
              intro v hv
              exact Subgraph.IsMatching.edgeIncidenceSum_le_one (G := G) hM v
        _ = (U.ncard : ℝ) := by
            simp [Set.ncard_eq_toFinset_card']
    have hcut_nonneg :
        0 ≤ (G.cutEdgeFinset U).sum (M.edgeIncidenceVector ℝ) := by
      exact Finset.sum_nonneg fun e _ ↦ Subgraph.edgeIncidenceVector_nonneg (G := G) M e
    have htwo_le_real :
        2 * (G.inducedEdgeCoordFinset U).sum (M.edgeIncidenceVector ℝ) ≤ (U.ncard : ℝ) := by
      rw [sum_incidence_eq_two_mul_induced_add_cut
          (G := G) (S := U) (x := M.edgeIncidenceVector ℝ)] at hdegree_le
      nlinarith
    have htwo_le_nat : 2 * m ≤ U.ncard := by
      have hreal : (2 : ℝ) * m ≤ (U.ncard : ℝ) := by
        simpa [hsum_card, two_mul] using htwo_le_real
      exact_mod_cast hreal
    rcases hU with ⟨k, hk⟩
    have hm_le_nat : m ≤ k := by
      omega
    have hm_le_real : (m : ℝ) ≤ ((U.ncard : ℝ) - 1) / 2 := by
      rw [hk]
      norm_num
      exact_mod_cast hm_le_nat
    simpa [hsum_card] using hm_le_real

/-- The set of edge vectors satisfying the matching inequalities is convex. -/
lemma convex_matchingConstraintSet :
    Convex ℝ (matchingConstraintSet G) := by
  intro x hx y hy a b ha hb hab
  rcases (SimpleGraph.mem_matchingConstraintSet_iff (G := G) (x := x)).1 hx with
    ⟨hx_nonneg, hx_deg, hx_odd⟩
  rcases (SimpleGraph.mem_matchingConstraintSet_iff (G := G) (x := y)).1 hy with
    ⟨hy_nonneg, hy_deg, hy_odd⟩
  refine (SimpleGraph.mem_matchingConstraintSet_iff (G := G) (x := a • x + b • y)).2 ?_
  refine ⟨?_, ?_, ?_⟩
  · intro e
    -- Coordinatewise nonnegativity is preserved by convex combinations.
    change 0 ≤ a * x e + b * y e
    nlinarith [hx_nonneg e, hy_nonneg e, ha, hb]
  · intro v
    -- The incident-edge sums are affine in the ambient edge coordinates.
    have hxv := hx_deg v
    have hyv := hy_deg v
    calc
      (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum
          (a • x + b • y) =
          a *
              (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x +
            b *
              (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum y := by
            simp [Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum,
              mul_comm, mul_left_comm, mul_assoc]
      _ ≤ a * 1 + b * 1 := by
            nlinarith [hxv, hyv, ha, hb]
      _ = 1 := by nlinarith [hab]
  · intro U hU
    -- The odd-set inequalities are also affine.
    have hxU := hx_odd U hU
    have hyU := hy_odd U hU
    calc
      (G.inducedEdgeCoordFinset U).sum (a • x + b • y) = a * (G.inducedEdgeCoordFinset U).sum x + b * (G.inducedEdgeCoordFinset U).sum y := by
        simp [Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum,
          mul_comm, mul_left_comm, mul_assoc]
      _ ≤ a * (((U.ncard : ℝ) - 1) / 2) + b * (((U.ncard : ℝ) - 1) / 2) := by
            nlinarith [hxU, hyU, ha, hb]
      _ = ((U.ncard : ℝ) - 1) / 2 := by
            rw [← add_mul, hab, one_mul]

/-- The matching constraint set is compact because it is closed inside
the edge-coordinate cube `[0,1]^E`. -/
lemma isCompact_matchingConstraintSet :
    IsCompact (matchingConstraintSet G) := by
  have hclosed : IsClosed (matchingConstraintSet G) := by
    have hrepr :
        matchingConstraintSet G =
          ((⋂ e : G.edgeSet, {x : G.edgeSet → ℝ | 0 ≤ x e}) ∩
              ⋂ v : V,
                {x : G.edgeSet → ℝ |
                  (Finset.univ.filter
                    fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x ≤ 1}) ∩
            ⋂ U : Set V,
              {x : G.edgeSet → ℝ |
                Odd U.ncard → (G.inducedEdgeCoordFinset U).sum x ≤ ((U.ncard : ℝ) - 1) / 2} := by
      ext x
      simp [SimpleGraph.mem_matchingConstraintSet_iff, and_assoc]
    rw [hrepr]
    have hcoordClosed :
        IsClosed (⋂ e : G.edgeSet, {x : G.edgeSet → ℝ | 0 ≤ x e}) := by
      refine isClosed_iInter fun e : G.edgeSet ↦ ?_
      change IsClosed ((ContinuousLinearMap.proj e : StrongDual ℝ (G.edgeSet → ℝ)) ⁻¹'
        Set.Ici (0 : ℝ))
      exact isClosed_Ici.preimage (ContinuousLinearMap.proj e).continuous
    have hdegClosed :
        IsClosed
          (⋂ v : V,
            {x : G.edgeSet → ℝ |
              (Finset.univ.filter
                fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x ≤ 1}) := by
      refine isClosed_iInter fun v : V ↦ ?_
      let incidenceMap : (G.edgeSet → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦
            (Finset.univ.filter
              fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x
          map_add' := by
            intro x y
            simp [Finset.sum_add_distrib]
          map_smul' := by
            intro c x
            simp [smul_eq_mul, Finset.mul_sum] }
      change IsClosed (incidenceMap ⁻¹' Set.Iic (1 : ℝ))
      exact isClosed_Iic.preimage incidenceMap.continuous_of_finiteDimensional
    have hoddClosed :
        IsClosed
          (⋂ U : Set V,
            {x : G.edgeSet → ℝ |
              Odd U.ncard → (G.inducedEdgeCoordFinset U).sum x ≤ ((U.ncard : ℝ) - 1) / 2}) := by
      refine isClosed_iInter fun U : Set V ↦ ?_
      by_cases hU : Odd U.ncard
      · let oddMap : (G.edgeSet → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun x ↦ (G.inducedEdgeCoordFinset U).sum x
            map_add' := by
              intro x y
              simp [Finset.sum_add_distrib]
            map_smul' := by
              intro c x
              simp [smul_eq_mul, Finset.mul_sum] }
        have hEq :
            {x : G.edgeSet → ℝ |
              Odd U.ncard → (G.inducedEdgeCoordFinset U).sum x ≤ ((U.ncard : ℝ) - 1) / 2} =
              {x : G.edgeSet → ℝ | (G.inducedEdgeCoordFinset U).sum x ≤ ((U.ncard : ℝ) - 1) / 2} := by
          ext x
          simp [hU]
        rw [hEq]
        change IsClosed (oddMap ⁻¹' Set.Iic ((((U.ncard : ℝ) - 1) / 2)))
        exact isClosed_Iic.preimage oddMap.continuous_of_finiteDimensional
      · have hEq :
            {x : G.edgeSet → ℝ |
              Odd U.ncard → (G.inducedEdgeCoordFinset U).sum x ≤ ((U.ncard : ℝ) - 1) / 2} = Set.univ := by
          ext x
          simp [hU]
        rw [hEq]
        exact isClosed_univ
    simpa [Set.inter_assoc] using hcoordClosed.inter (hdegClosed.inter hoddClosed)
  have hsubset_cube : matchingConstraintSet G ⊆ Set.Icc (0 : G.edgeSet → ℝ) 1 := by
    intro x hx
    rcases (SimpleGraph.mem_matchingConstraintSet_iff (G := G) (x := x)).1 hx with
      ⟨hx_nonneg, -, -⟩
    refine ⟨hx_nonneg, ?_⟩
    intro e
    exact edge_le_one_of_mem_matchingConstraintSet (G := G) hx e
  -- The feasible owner is closed and every coordinate lies in `[0,1]`.
  exact IsCompact.of_isClosed_subset isCompact_Icc hclosed hsubset_cube

/-- Every integral feasible point of `matchingConstraintSet G` is the
incidence vector of a matching. -/
lemma exists_matching_of_mem_constraints_of_integer
    {x : G.edgeSet → ℝ}
    (hx : x ∈ matchingConstraintSet G)
    (hxInt : x ∈ Set.range (fun z : G.edgeSet → ℤ ↦ Int.cast ∘ z)) :
    ∃ M : G.Subgraph, M.IsMatching ∧ x = M.edgeIncidenceVector ℝ := by
  rcases hxInt with ⟨z, rfl⟩
  rcases (SimpleGraph.mem_matchingConstraintSet_iff
      (G := G) (x := fun f ↦ (z f : ℝ))).1 hx with ⟨hx_nonneg, hx_deg, -⟩
  have hz01 : ∀ e : G.edgeSet, ((z e : ℝ) = 0 ∨ (z e : ℝ) = 1) := by
    intro e
    have hz_nonneg : (0 : ℤ) ≤ z e := by
      exact_mod_cast hx_nonneg e
    have hz_le_one : z e ≤ 1 := by
      have hreal : ((z e : ℝ) ≤ 1) := by
        simpa using edge_le_one_of_mem_matchingConstraintSet
          (G := G) (x := fun f ↦ (z f : ℝ)) hx e
      exact_mod_cast hreal
    interval_cases z e <;> simp
  let M : G.Subgraph :=
    { verts := {v : V | ∃ w, ∃ h : G.Adj v w, (z ⟨s(v, w), G.mem_edgeSet.2 h⟩ : ℝ) = 1}
      Adj := fun v w ↦ ∃ h : G.Adj v w, (z ⟨s(v, w), G.mem_edgeSet.2 h⟩ : ℝ) = 1
      adj_sub := fun h ↦ h.1
      edge_vert := by
        intro v w h
        exact ⟨w, h⟩
      symm := by
        constructor
        intro v w h
        rcases h with ⟨hvw, hxvw⟩
        refine ⟨hvw.symm, ?_⟩
        simpa [Sym2.eq_swap] using hxvw }
  have hM_edge_iff (e : G.edgeSet) : e.1 ∈ M.edgeSet ↔ (z e : ℝ) = 1 := by
    have hadj : G.Adj e.1.out.1 e.1.out.2 := by
      rw [← G.mem_edgeSet]
      simpa [e.1.out_eq] using e.2
    rw [← e.1.out_eq, Subgraph.mem_edgeSet]
    constructor
    · rintro ⟨hG, hz⟩
      have hSubtype :
          (⟨s(e.1.out.1, e.1.out.2), G.mem_edgeSet.2 hG⟩ : G.edgeSet) = e := by
        apply Subtype.ext
        exact e.1.out_eq
      simpa [hSubtype] using hz
    · intro hz
      refine ⟨hadj, ?_⟩
      have hSubtype :
          (⟨s(e.1.out.1, e.1.out.2), G.mem_edgeSet.2 hadj⟩ : G.edgeSet) = e := by
        apply Subtype.ext
        exact e.1.out_eq
      simpa [hSubtype] using hz
  have hM_matching : M.IsMatching := by
    intro v hv
    rcases hv with ⟨w, hvw, hvw_one⟩
    refine ⟨w, ⟨hvw, hvw_one⟩, ?_⟩
    intro w' hw'
    by_contra hneq
    let e : G.edgeSet := ⟨s(v, w), hvw⟩
    let e' : G.edgeSet := ⟨s(v, w'), hw'.1⟩
    have he_mem :
        e ∈ Finset.univ.filter fun f : G.edgeSet ↦ (f : Sym2 V) ∈ G.incidenceFinset v := by
      simp [e, SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff]
    have he'_mem :
        e' ∈ Finset.univ.filter fun f : G.edgeSet ↦ (f : Sym2 V) ∈ G.incidenceFinset v := by
      simp [e', SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff]
    have he_ne : e ≠ e' := by
      intro heq
      apply hneq
      have hsymm : s(v, w) = s(v, w') := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hsymm with hpair | hpair
      · exact hpair.2.symm
      · exact (hw'.1.ne hpair.1).elim
    let I : Finset G.edgeSet :=
      Finset.univ.filter fun f : G.edgeSet ↦ (f : Sym2 V) ∈ G.incidenceFinset v
    have hsum_le :
        I.sum (fun f ↦ (z f : ℝ)) ≤ 1 := by
      simpa [I] using hx_deg v
    have hsum_split :
        (z e : ℝ) + (I.erase e).sum (fun f ↦ (z f : ℝ)) = I.sum (fun f ↦ (z f : ℝ)) := by
      exact Finset.add_sum_erase I (fun f ↦ (z f : ℝ)) he_mem
    have hrest_nonneg :
        0 ≤ (I.erase e).sum (fun f ↦ (z f : ℝ)) := by
      exact Finset.sum_nonneg fun f hf ↦ hx_nonneg f
    have hrest_eq_zero :
        (I.erase e).sum (fun f ↦ (z f : ℝ)) = 0 := by
      have hsum_le' := hsum_le
      rw [← hsum_split] at hsum_le'
      have hz_e_one : (z e : ℝ) = 1 := by
        simpa [e] using hvw_one
      have hrest_le_zero :
          (I.erase e).sum (fun f ↦ (z f : ℝ)) ≤ 0 := by
        linarith
      exact le_antisymm hrest_le_zero hrest_nonneg
    have he'_erase : e' ∈ I.erase e := by
      exact Finset.mem_erase.mpr ⟨he_ne.symm, by simpa [I] using he'_mem⟩
    have hz_e'_le :
        (z e' : ℝ) ≤ (I.erase e).sum (fun f ↦ (z f : ℝ)) := by
      exact Finset.single_le_sum (fun f _ ↦ hx_nonneg f) he'_erase
    have : (z e' : ℝ) = 0 := by
      have hz_e'_nonneg : 0 ≤ (z e' : ℝ) := hx_nonneg e'
      rw [hrest_eq_zero] at hz_e'_le
      exact le_antisymm hz_e'_le hz_e'_nonneg
    rw [hw'.2] at this
    norm_num at this
  refine ⟨M, hM_matching, ?_⟩
  -- The reconstructed support subgraph matches the original `0/1` edge coordinates exactly.
  funext e
  rcases hz01 e with he0 | he1
  · rw [SimpleGraph.Subgraph.edgeIncidenceVector_apply]
    rw [hM_edge_iff]
    simp [he0]
  · rw [SimpleGraph.Subgraph.edgeIncidenceVector_apply]
    rw [hM_edge_iff]
    simp [he1]

/-- Any point satisfying the perfect-matching constraints also satisfies
the matching constraints. -/
lemma mem_matchingConstraints_of_mem_perfectConstraints {x : G.edgeSet → ℝ}
    (hx : x ∈ perfectMatchingConstraintSet G) :
    x ∈ matchingConstraintSet G := by
  rcases (SimpleGraph.mem_perfectMatchingConstraintSet_iff (G := G) (x := x)).1 hx with
    ⟨hx_nonneg, hx_deg, hx_cut⟩
  rw [SimpleGraph.mem_matchingConstraintSet_iff]
  refine ⟨hx_nonneg, ?_, ?_⟩
  · intro v
    linarith [hx_deg v]
  · intro S hS
    have hdegreeSum :
        Finset.sum S.toFinite.toFinset
          (fun v ↦
            (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x) =
          (S.ncard : ℝ) :=
      incidenceSum_eq_card_of_eq_one (G := G) hx_deg S
    have hsplit :
        Finset.sum S.toFinite.toFinset
          (fun v ↦
            (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x) =
          2 * (G.inducedEdgeCoordFinset S).sum x + (G.cutEdgeFinset S).sum x := by
      simpa using sum_incidence_eq_two_mul_induced_add_cut (G := G) S x
    have hcut_lb : 1 ≤ (G.cutEdgeFinset S).sum x := hx_cut S hS
    linarith

/-- Every convex combination of matching incidence vectors satisfies the matching constraints. -/
lemma matchingPolytope_subset_matchingConstraintSet :
    matchingIncidencePolytope G ⊆ matchingConstraintSet G := by
  rw [SimpleGraph.matchingIncidencePolytope]
  -- The convex hull stays in the feasible owner once every matching generator is feasible.
  refine convexHull_min ?_ (convex_matchingConstraintSet (G := G))
  rintro x ⟨M, hM, rfl⟩
  exact hM.edgeIncidenceVector_mem_constraints

end SimpleGraph
