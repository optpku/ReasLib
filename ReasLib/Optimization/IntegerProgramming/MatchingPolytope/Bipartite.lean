/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.MatchingPolytope.Constraints
public import ReasLib.Combinatorics.SimpleGraph.IncidenceSums
public import ReasLib.Combinatorics.SimpleGraph.Incidence
import ReasLib.Combinatorics.SimpleGraph.IncidenceUnimodular
import ReasLib.Optimization.IntegerProgramming.Integral
import ReasLib.Optimization.IntegerProgramming.TotalUnimodularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matching polytopes of bipartite graphs

On a finite bipartite graph, the matching polytope is described by nonnegative
edge weights whose incident sum at each vertex is at most one. Requiring each
sum to equal one gives the perfect matching polytope. Total unimodularity of
the bipartite incidence matrix makes the degree relaxation integral, and its
integer points are exactly matching incidence vectors.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.4.
-/

public section

noncomputable section

open scoped BigOperators Classical Matrix

open ReasLib.Optimization.IntegerProgramming

namespace SimpleGraph

universe u

variable {V : Type u} (G : SimpleGraph V) [Fintype V]

/-- Reindex native edge-coordinate vectors by the canonical
enumeration of `G.edgeSet`. -/
private noncomputable def graphEdgeCoordinates
    (x : G.edgeSet → ℝ) : Fin (Nat.card G.edgeSet) → ℝ :=
  fun j ↦ x ((Finite.equivFin G.edgeSet).symm j)

/-- The inverse coordinate reindexing sends `Fin`-indexed vectors back
to the native `G.edgeSet` coordinates. -/
private noncomputable abbrev graphEdgeCoordinateReindex :
    (Fin (Nat.card G.edgeSet) → ℝ) ≃ₗ[ℝ] (G.edgeSet → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ (Finite.equivFin G.edgeSet)

/-- Evaluating the reindexed coordinate vector at an edge recovers the
corresponding finite coordinate. -/
@[simp] private theorem graphEdgeCoordinateReindex_apply
    (y : Fin (Nat.card G.edgeSet) → ℝ) (e : G.edgeSet) :
    graphEdgeCoordinateReindex (G := G) y e = y ((Finite.equivFin G.edgeSet) e) := by
  -- This is the defining formula of `LinearEquiv.funCongrLeft`.
  rw [graphEdgeCoordinateReindex, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

/-- Reindexing native edge coordinates to `Fin` and back is the
identity. -/
@[simp] private theorem graphEdgeCoordinateReindex_graphEdgeCoordinates
    (x : G.edgeSet → ℝ) :
    graphEdgeCoordinateReindex (G := G) (graphEdgeCoordinates (G := G) x) = x := by
  -- This is the `apply_symm_apply` identity for the canonical coordinate equivalence.
  change graphEdgeCoordinateReindex (G := G)
      ((graphEdgeCoordinateReindex (G := G)).symm x) = x
  exact LinearEquiv.apply_symm_apply (graphEdgeCoordinateReindex (G := G)) x

/-- The induced-edge sum on `U` is bounded by either slice of a
compatible bipartition, because summing the degree bounds on that slice counts every induced edge
at least once. -/
private lemma inducedEdgeSum_le_bipartitionSlice
    {L R U : Set V} (hLR : G.IsBipartiteWith L R) {x : G.edgeSet → ℝ}
    (hx_nonneg : ∀ e, 0 ≤ x e)
    (hx_deg : ∀ v : V, ((G.edgeIncMatrix ℝ).mulVec x) v ≤ 1) :
    (G.inducedEdgeCoordFinset U).sum x ≤ ((U ∩ L).ncard : ℝ) := by
  let S : Finset V := U.toFinset.filter fun v ↦ v ∈ L
  have hSset : (S : Set V) = U ∩ L := by
    -- The chosen finset slice is exactly the `U ∩ L` vertex set.
    ext v
    simp [S]
  have hsubset : G.inducedEdgeCoordFinset U ⊆ G.cutEdgeFinset (S : Set V) := by
    intro e he
    have hadj : G.Adj e.1.out.1 e.1.out.2 := by
      have he' : s(e.1.out.1, e.1.out.2) ∈ G.edgeSet := by
        simp [e.1.out_eq]
      exact G.mem_edgeSet.mp he'
    have hEnds : e.1.out.1 ∈ U ∧ e.1.out.2 ∈ U := by
      rw [mem_inducedEdgeCoordFinset_iff, ← e.1.out_eq, SimpleGraph.Subgraph.mem_edgeSet] at he
      simpa [SimpleGraph.Subgraph.induce, hadj] using he
    apply (mem_cutEdgeFinset_iff G).2
    rw [hSset]
    rcases hLR.mem_of_adj hadj with hLeftRight | hRightLeft
    · refine ⟨e.1.out.1, ⟨hEnds.1, hLeftRight.1⟩, e.1.out.2, ?_, e.1.out_eq⟩
      exact fun hv ↦ Set.disjoint_left.mp hLR.disjoint hv.2 hLeftRight.2
    · refine ⟨e.1.out.2, ⟨hEnds.2, hRightLeft.2⟩, e.1.out.1, ?_, ?_⟩
      · exact fun hv ↦ Set.disjoint_left.mp hLR.disjoint hv.2 hRightLeft.1
      · exact Sym2.eq_swap.trans e.1.out_eq
  have hInduced_le_cut :
      (G.inducedEdgeCoordFinset U).sum x ≤ (G.cutEdgeFinset (S : Set V)).sum x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset fun e _ _ ↦ hx_nonneg e
  have hCut_le_degreeSum :
      (G.cutEdgeFinset (S : Set V)).sum x ≤
        Finset.sum S
          (fun v ↦
            (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x) := by
    have hsplit := sum_incidence_eq_two_mul_induced_add_cut (G := G) (S : Set V) x
    have hnonneg_slice : 0 ≤ (G.inducedEdgeCoordFinset (S : Set V)).sum x :=
      Finset.sum_nonneg fun e _ ↦ hx_nonneg e
    simp only [Finset.toFinset_coe] at hsplit
    linarith
  have hDegreeSum_le_card :
      Finset.sum S
        (fun v ↦
          (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x) ≤
        ((U ∩ L).ncard : ℝ) := by
    calc
      Finset.sum S
          (fun v ↦
            (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x) ≤
          Finset.sum S (fun _ ↦ (1 : ℝ)) := by
            -- Sum the pointwise row bounds over the chosen slice.
            refine Finset.sum_le_sum ?_
            intro v hv
            simpa [edgeIncMatrix_mulVec_apply (G := G) x v] using hx_deg v
      _ = (S.card : ℝ) := by
            simp
      _ = (((S : Set V).ncard : ℕ) : ℝ) := by
            simp
      _ = ((U ∩ L).ncard : ℝ) := by
            rw [hSset]
  exact hInduced_le_cut.trans (hCut_le_degreeSum.trans hDegreeSum_le_card)

/-- On a bipartite graph, the odd-set inequalities follow from
nonnegativity and the incidence-matrix degree upper bounds. -/
private lemma bipartiteOddSetBound_of_degreeUpperBounds
    (hG : G.IsBipartite) {x : G.edgeSet → ℝ}
    (hx_nonneg : ∀ e, 0 ≤ x e)
    (hx_deg : ∀ v : V, ((G.edgeIncMatrix ℝ).mulVec x) v ≤ 1) :
    ∀ U : Set V, Odd U.ncard → (G.inducedEdgeCoordFinset U).sum x ≤ ((U.ncard : ℝ) - 1) / 2 := by
  intro U hUodd
  rcases hG.exists_isBipartiteWith with ⟨L, R, hLR⟩
  -- Route correction: use the new slice bound twice and then finish with odd-cardinality
  -- arithmetic on the two bipartition slices of `U`.
  have hLeftSlice :
      (G.inducedEdgeCoordFinset U).sum x ≤ ((U ∩ L).ncard : ℝ) :=
    inducedEdgeSum_le_bipartitionSlice (G := G) (L := L) (R := R) (U := U) hLR
      hx_nonneg hx_deg
  have hRightSlice :
      (G.inducedEdgeCoordFinset U).sum x ≤ ((U ∩ R).ncard : ℝ) :=
    inducedEdgeSum_le_bipartitionSlice (G := G) (L := R) (R := L) (U := U) hLR.symm
      hx_nonneg hx_deg
  have hdisj : Disjoint (U ∩ L) (U ∩ R) := by
    -- The two slices are disjoint because the ambient bipartition is disjoint.
    rw [Set.disjoint_left]
    intro v hvL hvR
    exact (Set.disjoint_left.mp hLR.disjoint) hvL.2 hvR.2
  have hSliceSum :
      (U ∩ L).ncard + (U ∩ R).ncard ≤ U.ncard := by
    -- The two slices form a disjoint subset of `U`.
    calc
      (U ∩ L).ncard + (U ∩ R).ncard = ((U ∩ L) ∪ (U ∩ R)).ncard := by
        symm
        exact Set.ncard_union_eq hdisj
      _ ≤ U.ncard := by
        refine Set.ncard_le_ncard ?_
        intro v hv
        rcases hv with hv | hv
        · exact hv.1
        · exact hv.1
  have hMinNat : Nat.min (U ∩ L).ncard (U ∩ R).ncard ≤ (U.ncard - 1) / 2 := by
    rcases hUodd with ⟨k, hk⟩
    have hSliceSum' : (U ∩ L).ncard + (U ∩ R).ncard ≤ 2 * k + 1 := by
      simpa [hk] using hSliceSum
    have hMinLe : Nat.min (U ∩ L).ncard (U ∩ R).ncard ≤ k := by
      have hMinLeLeft : Nat.min (U ∩ L).ncard (U ∩ R).ncard ≤ (U ∩ L).ncard :=
        Nat.min_le_left _ _
      have hMinLeRight : Nat.min (U ∩ L).ncard (U ∩ R).ncard ≤ (U ∩ R).ncard :=
        Nat.min_le_right _ _
      omega
    simpa [hk] using hMinLe
  have hMinReal :
      (Nat.min (U ∩ L).ncard (U ∩ R).ncard : ℝ) ≤ ((U.ncard : ℝ) - 1) / 2 := by
    rcases hUodd with ⟨k, hk⟩
    have hMinLe : (Nat.min (U ∩ L).ncard (U ∩ R).ncard : ℝ) ≤ k := by
      have hMinLeNat : Nat.min (U ∩ L).ncard (U ∩ R).ncard ≤ k := by
        have hSliceSum' : (U ∩ L).ncard + (U ∩ R).ncard ≤ 2 * k + 1 := by
          simpa [hk] using hSliceSum
        have hMinLeLeft : Nat.min (U ∩ L).ncard (U ∩ R).ncard ≤ (U ∩ L).ncard :=
          Nat.min_le_left _ _
        have hMinLeRight : Nat.min (U ∩ L).ncard (U ∩ R).ncard ≤ (U ∩ R).ncard :=
          Nat.min_le_right _ _
        omega
      exact_mod_cast hMinLeNat
    have hkReal : ((U.ncard : ℝ) - 1) / 2 = k := by
      norm_num [hk]
    rw [hkReal]
    exact hMinLe
  have hMinSlice :
      (G.inducedEdgeCoordFinset U).sum x ≤ (Nat.min (U ∩ L).ncard (U ∩ R).ncard : ℝ) := by
    -- The induced-edge sum is bounded by both slices, hence by their minimum.
    simpa [Nat.cast_min] using (le_min hLeftSlice hRightSlice)
  exact hMinSlice.trans hMinReal

/-- For a bipartite graph, the full matching constraint system reduces to its incidence-matrix
formulation. -/
theorem matchingConstraintSet_eq_setOf_mulVec_le_one
    (hG : G.IsBipartite) :
    matchingConstraintSet G = {x | (G.edgeIncMatrix ℝ).mulVec x ≤ 1 ∧ ∀ e, 0 ≤ x e} := by
  ext x
  constructor
  · intro hx
    rcases (mem_matchingConstraintSet_iff (G := G) (x := x)).1 hx with
      ⟨hx_nonneg, hx_deg, _⟩
    refine ⟨?_, hx_nonneg⟩
    intro v
    simpa [edgeIncMatrix_mulVec_apply (G := G) x v] using hx_deg v
  · rintro ⟨hx_deg, hx_nonneg⟩
    refine (mem_matchingConstraintSet_iff (G := G) (x := x)).2 ?_
    refine ⟨hx_nonneg, ?_, ?_⟩
    · intro v
      simpa [edgeIncMatrix_mulVec_apply (G := G) x v] using hx_deg v
    · intro U hUodd
      exact bipartiteOddSetBound_of_degreeUpperBounds (G := G) hG hx_nonneg hx_deg U hUodd

/-- For a bipartite graph, the full perfect-matching constraint system reduces to its
incidence-matrix formulation. -/
theorem perfectMatchingConstraintSet_eq_setOf_mulVec_eq_one
    (hG : G.IsBipartite) :
    perfectMatchingConstraintSet G = {x | (G.edgeIncMatrix ℝ).mulVec x = 1 ∧ ∀ e, 0 ≤ x e} :=
  by
    ext x
    constructor
    · intro hx
      rcases (mem_perfectMatchingConstraintSet_iff (G := G) (x := x)).1 hx with
        ⟨hx_nonneg, hx_deg, hx_cut⟩
      refine ⟨?_, hx_nonneg⟩
      funext v
      -- Rewrite each degree equation as the corresponding incidence-matrix row equation.
      simpa [edgeIncMatrix_mulVec_apply (G := G) x v] using hx_deg v
    · rintro ⟨hx_eq, hx_nonneg⟩
      refine (mem_perfectMatchingConstraintSet_iff (G := G) (x := x)).2 ?_
      refine ⟨hx_nonneg, ?_, ?_⟩
      · intro v
        -- Read the coordinatewise matrix equation back as the degree equation at `v`.
        simpa [edgeIncMatrix_mulVec_apply (G := G) x v] using congrFun hx_eq v
      · intro S hSodd
        have hx_deg_le : ∀ v : V, ((G.edgeIncMatrix ℝ).mulVec x) v ≤ 1 := by
          intro v
          -- Equality with the all-ones vector implies the weaker degree upper bound.
          simpa using le_of_eq (congrFun hx_eq v)
        have hinduced :
            (G.inducedEdgeCoordFinset S).sum x ≤ ((S.ncard : ℝ) - 1) / 2 :=
          bipartiteOddSetBound_of_degreeUpperBounds (G := G) hG hx_nonneg hx_deg_le S hSodd
        have hsum_rows :
            Finset.sum S.toFinset
              (fun v ↦
                (Finset.univ.filter
                  fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x) =
              (S.ncard : ℝ) := by
          -- Summing the degree equations over the odd set counts one unit at each vertex.
          calc
            Finset.sum S.toFinset
                (fun v ↦
                  (Finset.univ.filter
                    fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x) =
                Finset.sum S.toFinset (fun _ : V ↦ (1 : ℝ)) := by
                  refine Finset.sum_congr rfl ?_
                  intro v hv
                  simpa [edgeIncMatrix_mulVec_apply (G := G) x v] using congrFun hx_eq v
            _ = (S.toFinset.card : ℝ) := by simp
            _ = (S.ncard : ℝ) := by rw [← Set.ncard_eq_toFinset_card']
        have hcut :
            1 ≤ (G.cutEdgeFinset S).sum x := by
          -- Combine the row-sum decomposition with the odd-set upper bound on the induced edges.
          have hdecomp :=
            sum_incidence_eq_two_mul_induced_add_cut (G := G) S x
          linarith
        exact hcut

/-- Every feasible edge coordinate is bounded above by `1`. -/
private lemma edge_coordinate_le_one_of_nonneg_mulVec_le_one
    {x : G.edgeSet → ℝ}
    (hx_nonneg : ∀ e, 0 ≤ x e)
    (hx_deg : ∀ v : V, ((G.edgeIncMatrix ℝ).mulVec x) v ≤ 1)
    (e : G.edgeSet) :
    x e ≤ 1 := by
  let I : Finset G.edgeSet :=
    Finset.univ.filter fun f : G.edgeSet ↦ (f : Sym2 V) ∈ G.incidenceFinset e.1.out.1
  have heI : e ∈ I := by
    simp [I, SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff,
      Sym2.out_fst_mem]
  have hsingle : x e ≤ I.sum x := by
    exact Finset.single_le_sum (fun f _ ↦ hx_nonneg f) heI
  have hsum_le : I.sum x ≤ 1 := by
    simpa [I, edgeIncMatrix_mulVec_apply (G := G) x e.1.out.1] using hx_deg e.1.out.1
  exact hsingle.trans hsum_le

/-- An integral feasible edge coordinate is either `0` or `1`. -/
private lemma edge_coordinate_eq_zero_or_one_of_nonneg_mulVec_le_one_of_integer
    {x : G.edgeSet → ℝ}
    (hx_int : x ∈ Set.range (fun z : G.edgeSet → ℤ ↦ Int.cast ∘ z))
    (hx_nonneg : ∀ e, 0 ≤ x e)
    (hx_deg : ∀ v : V, ((G.edgeIncMatrix ℝ).mulVec x) v ≤ 1)
    (e : G.edgeSet) :
    x e = 0 ∨ x e = 1 := by
  rcases hx_int with ⟨z, rfl⟩
  have hz_nonneg : (0 : ℤ) ≤ z e := by
    have hreal : (0 : ℝ) ≤ (z e : ℝ) := by simpa using hx_nonneg e
    exact_mod_cast hreal
  have hz_le_one : z e ≤ 1 := by
    have hreal : ((z e : ℝ) ≤ 1) := by
      simpa using edge_coordinate_le_one_of_nonneg_mulVec_le_one (G := G)
        (x := Int.cast ∘ z) hx_nonneg hx_deg e
    exact_mod_cast hreal
  have hz_cases : z e = 0 ∨ z e = 1 := by
    omega
  rcases hz_cases with hzero | hone
  · left
    simpa using congrArg (fun n : ℤ ↦ (n : ℝ)) hzero
  · right
    simpa using congrArg (fun n : ℤ ↦ (n : ℝ)) hone

/-- The support subgraph of a `0,1` edge vector, with only the covered
vertices retained. -/
private abbrev integralSupportSubgraph (x : G.edgeSet → ℝ) : G.Subgraph where
  verts := {v : V | ∃ w, ∃ h : G.Adj v w, x ⟨s(v, w), G.mem_edgeSet.2 h⟩ = 1}
  Adj := fun v w ↦ ∃ h : G.Adj v w, x ⟨s(v, w), G.mem_edgeSet.2 h⟩ = 1
  adj_sub := fun h ↦ h.1
  edge_vert := by
    intro v w h
    exact ⟨w, h⟩
  symm := ⟨by
    intro v w h
    rcases h with ⟨hvw, hxvw⟩
    refine ⟨hvw.symm, ?_⟩
    simpa [Sym2.eq_swap] using hxvw⟩

omit [Fintype V] in
/-- Adjacency in the support subgraph means the corresponding edge
coordinate is `1`. -/
private theorem integralSupportSubgraph_adj_iff (x : G.edgeSet → ℝ) {u v : V} :
    (integralSupportSubgraph (G := G) x).Adj u v ↔
      ∃ h : G.Adj u v, x ⟨s(u, v), G.mem_edgeSet.2 h⟩ = 1 := by
  rfl

omit [Fintype V] in
/-- An ambient edge lies in the support subgraph exactly when its
coordinate is `1`. -/
private lemma integralSupportSubgraph_mem_edgeSet_iff
    (x : G.edgeSet → ℝ) (e : G.edgeSet) :
    e.1 ∈ (integralSupportSubgraph (G := G) x).edgeSet ↔ x e = 1 := by
  have hadj : G.Adj e.1.out.1 e.1.out.2 := by
    rw [← G.mem_edgeSet]
    simp [e.1.out_eq]
  rw [← e.1.out_eq, Subgraph.mem_edgeSet, integralSupportSubgraph_adj_iff]
  constructor
  · rintro ⟨hG, hx⟩
    have hSubtype :
        (⟨s(e.1.out.1, e.1.out.2), G.mem_edgeSet.2 hG⟩ : G.edgeSet) = e := by
      apply Subtype.ext
      exact e.1.out_eq
    simpa [hSubtype] using hx
  · intro hx
    refine ⟨hadj, ?_⟩
    have hSubtype :
        (⟨s(e.1.out.1, e.1.out.2), G.mem_edgeSet.2 hadj⟩ : G.edgeSet) = e := by
      apply Subtype.ext
      exact e.1.out_eq
    simpa [hSubtype] using hx

/-- Every covered vertex of an integral feasible point has a unique
support neighbor. -/
private lemma existsUnique_supportNeighbor_of_nonneg_mulVec_le_one_of_integer
    {x : G.edgeSet → ℝ}
    (hx_int : x ∈ Set.range (fun z : G.edgeSet → ℤ ↦ Int.cast ∘ z))
    (hx_nonneg : ∀ e, 0 ≤ x e)
    (hx_deg : ∀ v : V, ((G.edgeIncMatrix ℝ).mulVec x) v ≤ 1)
    {v : V} (hv : v ∈ (integralSupportSubgraph (G := G) x).verts) :
    ∃! w : V, (integralSupportSubgraph (G := G) x).Adj v w := by
  rcases hv with ⟨w, hAdj_vw⟩
  rcases hAdj_vw with ⟨hvw, hxe⟩
  let I : Finset G.edgeSet :=
    Finset.univ.filter fun f : G.edgeSet ↦ (f : Sym2 V) ∈ G.incidenceFinset v
  let e : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.2 hvw⟩
  have heI : e ∈ I := by
    simp [I, e, SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff]
  have hsum_le : x e + (I.erase e).sum x ≤ 1 := by
    calc
      x e + (I.erase e).sum x = I.sum x := by
        exact Finset.add_sum_erase I x heI
      _ ≤ 1 := by
        simpa [I, edgeIncMatrix_mulVec_apply (G := G) x v] using hx_deg v
  have hxe_one : x e = 1 := by
    simpa [e] using hxe
  refine ⟨w, ⟨hvw, hxe⟩, ?_⟩
  intro u hu
  rcases hu with ⟨hvu, hxf⟩
  let f : G.edgeSet := ⟨s(v, u), G.mem_edgeSet.2 hvu⟩
  have hfI : f ∈ I := by
    simp [I, f, SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff]
  by_contra hwu
  have hfe : f ≠ e := by
    intro hfeEq
    apply hwu
    have hs : s(v, u) = s(v, w) := by
      simpa [f, e] using congrArg Subtype.val hfeEq
    exact Sym2.congr_right.mp hs
  have hf_erase : f ∈ I.erase e := Finset.mem_erase.mpr ⟨hfe, hfI⟩
  have hsum_erase_ge_one : 1 ≤ (I.erase e).sum x := by
    have hsingle : x f ≤ (I.erase e).sum x := by
      exact Finset.single_le_sum (fun g _ ↦ hx_nonneg g) hf_erase
    calc
      1 = x f := by simpa [f] using hxf.symm
      _ ≤ (I.erase e).sum x := hsingle
  linarith

/-- The support subgraph of an integral feasible point is a matching. -/
private lemma integralSupportSubgraph_isMatching_of_nonneg_mulVec_le_one_of_integer
    {x : G.edgeSet → ℝ}
    (hx_int : x ∈ Set.range (fun z : G.edgeSet → ℤ ↦ Int.cast ∘ z))
    (hx_nonneg : ∀ e, 0 ≤ x e)
    (hx_deg : ∀ v : V, ((G.edgeIncMatrix ℝ).mulVec x) v ≤ 1) :
    (integralSupportSubgraph (G := G) x).IsMatching := by
  intro v hv
  -- The matching API asks for a unique support neighbor at each covered vertex.
  exact existsUnique_supportNeighbor_of_nonneg_mulVec_le_one_of_integer
    (G := G) hx_int hx_nonneg hx_deg hv

/-- Every integral feasible point is the incidence vector of a
matching. -/
private lemma integerPoint_eq_subgraphIncidenceVector_of_nonneg_mulVec_le_one
    {x : G.edgeSet → ℝ}
    (hx_int : x ∈ Set.range (fun z : G.edgeSet → ℤ ↦ Int.cast ∘ z))
    (hx_nonneg : ∀ e, 0 ≤ x e)
    (hx_deg : ∀ v : V, ((G.edgeIncMatrix ℝ).mulVec x) v ≤ 1) :
    ∃ M : G.Subgraph, M.IsMatching ∧ x = M.edgeIncidenceVector ℝ := by
  let M : G.Subgraph := integralSupportSubgraph (G := G) x
  have hM : M.IsMatching :=
    integralSupportSubgraph_isMatching_of_nonneg_mulVec_le_one_of_integer
      (G := G) hx_int hx_nonneg hx_deg
  refine ⟨M, hM, ?_⟩
  funext e
  by_cases he : x e = 1
  · have heM : e.1 ∈ M.edgeSet := by
      simpa [M] using (integralSupportSubgraph_mem_edgeSet_iff (G := G) x e).2 he
    -- On the support, both the reconstructed vector and `x` equal `1`.
    simp [M, SimpleGraph.Subgraph.edgeIncidenceVector_apply, heM, he]
  · have hx0 : x e = 0 := by
      -- Off the support, integrality collapses the coordinate to `0`.
      rcases edge_coordinate_eq_zero_or_one_of_nonneg_mulVec_le_one_of_integer
          (G := G) hx_int hx_nonneg hx_deg e with hzero | hone
      · exact hzero
      · exact (he hone).elim
    have heM : e.1 ∉ M.edgeSet := by
      intro heM
      exact he ((integralSupportSubgraph_mem_edgeSet_iff (G := G) x e).1 (by simpa [M] using heM))
    -- Off the support, both the reconstructed vector and `x` vanish.
    simp [M, SimpleGraph.Subgraph.edgeIncidenceVector_apply, heM, hx0]

/-- Every integral feasible point is already one of the matching
polytope generators. -/
private lemma integerPoint_mem_matchingPolytope_of_nonneg_mulVec_le_one
    {x : G.edgeSet → ℝ}
    (hx_deg : ∀ v : V, ((G.edgeIncMatrix ℝ).mulVec x) v ≤ 1)
    (hx_nonneg : ∀ e, 0 ≤ x e)
    (hx_int : x ∈ Set.range (fun z : G.edgeSet → ℤ ↦ Int.cast ∘ z)) :
    x ∈ matchingIncidencePolytope G := by
  rcases integerPoint_eq_subgraphIncidenceVector_of_nonneg_mulVec_le_one
      (G := G) hx_int hx_nonneg hx_deg with ⟨M, hM, rfl⟩
  -- The reconstructed matching is one of the convex-hull generators.
  rw [SimpleGraph.matchingIncidencePolytope]
  exact subset_convexHull ℝ
    {x | ∃ M : G.Subgraph, M.IsMatching ∧ x = M.edgeIncidenceVector ℝ}
    ⟨M, hM, rfl⟩

omit [Fintype V] in
/-- Casting the integral incidence matrix to `ℝ` recovers the real
incidence matrix. -/
private lemma edgeIncMatrix_intCast :
    (G.edgeIncMatrix ℤ).map (Int.castRingHom ℝ) = G.edgeIncMatrix ℝ := by
  -- Both matrices encode the same `0,1` incidence pattern after coercion to `ℝ`.
  ext v e
  by_cases h : (e : Sym2 V) ∈ G.incidenceSet v
  · simp [SimpleGraph.edgeIncMatrix, Matrix.submatrix_apply,
      G.incMatrix_of_mem_incidenceSet (R := ℤ) h,
      G.incMatrix_of_mem_incidenceSet (R := ℝ) h]
  · simp [SimpleGraph.edgeIncMatrix, Matrix.submatrix_apply,
      G.incMatrix_of_notMem_incidenceSet (R := ℤ) h,
      G.incMatrix_of_notMem_incidenceSet (R := ℝ) h]

/-- The `Fin`-reindexed incidence matrix computes the same row sums as
the native `G.edgeSet`-indexed incidence matrix after coordinate transport. -/
private lemma reindexedEdgeIncMatrix_mulVec_apply
    (y : Fin (Nat.card G.edgeSet) → ℝ) (v : V) :
    ((((Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet) (G.edgeIncMatrix ℤ)).map
        (Int.castRingHom ℝ)) *ᵥ y) ((Finite.equivFin V) v)) =
      ((G.edgeIncMatrix ℝ).mulVec (graphEdgeCoordinateReindex (G := G) y)) v := by
  -- Expand the reindexed matrix-vector product and reindex the finite column sum back to
  -- `G.edgeSet`.
  calc
    ((((Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet) (G.edgeIncMatrix ℤ)).map
        (Int.castRingHom ℝ)) *ᵥ y) ((Finite.equivFin V) v)) =
        ∑ j : Fin (Nat.card G.edgeSet),
          ((((Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet) (G.edgeIncMatrix ℤ)).map
              (Int.castRingHom ℝ)) ((Finite.equivFin V) v) j) * y j) := by
          simp [Matrix.mulVec, dotProduct]
    _ = ∑ e : G.edgeSet, (((G.edgeIncMatrix ℤ) v e : ℝ) * y ((Finite.equivFin G.edgeSet) e)) := by
          refine Fintype.sum_equiv (Finite.equivFin G.edgeSet).symm _ _ ?_
          intro e
          rw [Equiv.apply_symm_apply]
          rw [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
          rfl
    _ = ∑ e : G.edgeSet, (G.edgeIncMatrix ℝ) v e * graphEdgeCoordinateReindex (G := G) y e := by
          refine Finset.sum_congr rfl ?_
          intro e he
          by_cases h : (e : Sym2 V) ∈ G.incidenceSet v
          · rw [graphEdgeCoordinateReindex_apply]
            simp [SimpleGraph.edgeIncMatrix, G.incMatrix_of_mem_incidenceSet (R := ℤ) h,
              G.incMatrix_of_mem_incidenceSet (R := ℝ) h]
          · rw [graphEdgeCoordinateReindex_apply]
            simp [SimpleGraph.edgeIncMatrix, G.incMatrix_of_notMem_incidenceSet (R := ℤ) h,
              G.incMatrix_of_notMem_incidenceSet (R := ℝ) h]
    _ = ((G.edgeIncMatrix ℝ).mulVec (graphEdgeCoordinateReindex (G := G) y)) v := by
          simp [Matrix.mulVec, dotProduct]

/-- Reindexing the edges identifies the matching degree-feasible set with the nonnegative
polyhedron of the `Fin`-indexed incidence matrix. -/
private theorem graphEdgeCoordinateReindex_mem_nonnegativeMatrixPolyhedron_iff
    {y : Fin (Nat.card G.edgeSet) → ℝ} :
    graphEdgeCoordinateReindex (G := G) y ∈
        {x : G.edgeSet → ℝ | (G.edgeIncMatrix ℝ).mulVec x ≤ 1 ∧ ∀ e, 0 ≤ x e} ↔
      y ∈ nonnegative_matrix_polyhedron
        (Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet) (G.edgeIncMatrix ℤ))
        (fun _ : Fin (Nat.card V) ↦ (1 : ℤ)) := by
  -- Translate the `Fin`-indexed polyhedron membership into the native row inequalities and
  -- coordinatewise nonnegativity constraints.
  rw [mem_nonnegative_matrix_polyhedron_iff]
  constructor
  · rintro ⟨hx_deg, hx_nonneg⟩
    refine ⟨?_, ?_⟩
    · intro i
      let v : V := (Finite.equivFin V).symm i
      -- Evaluate the native row inequality at the vertex corresponding to `i`.
      have hv : ((G.edgeIncMatrix ℝ).mulVec (graphEdgeCoordinateReindex (G := G) y)) v ≤ 1 :=
        hx_deg v
      have hv' :
          ((((Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
              (G.edgeIncMatrix ℤ)).map (Int.castRingHom ℝ)) *ᵥ y)
              ((Finite.equivFin V) v)) ≤ 1 := by
        rw [reindexedEdgeIncMatrix_mulVec_apply (G := G) y v]
        exact hv
      simpa [v, Matrix.mulVec, dotProduct] using hv'
    · intro j
      -- The edge-coordinate nonnegativity rewrites directly through the coordinate equivalence.
      have hj : 0 ≤ graphEdgeCoordinateReindex (G := G) y ((Finite.equivFin G.edgeSet).symm j) :=
        hx_nonneg ((Finite.equivFin G.edgeSet).symm j)
      have hj' : 0 ≤ y ((Finite.equivFin G.edgeSet) ((Finite.equivFin G.edgeSet).symm j)) := by
        simpa [graphEdgeCoordinateReindex_apply] using! hj
      exact (Equiv.apply_symm_apply (Finite.equivFin G.edgeSet) j) ▸ hj'
  · rintro ⟨hy_deg, hy_nonneg⟩
    refine ⟨?_, ?_⟩
    · intro v
      -- Read the `Fin`-row inequality back as the native incidence-matrix inequality at `v`.
      have hv :
          ∑ j, (((Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
              (G.edgeIncMatrix ℤ)) ((Finite.equivFin V) v) j : ℝ) * y j) ≤ (1 : ℝ) := by
        simpa using hy_deg ((Finite.equivFin V) v)
      have hv' :
          ((((Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
              (G.edgeIncMatrix ℤ)).map (Int.castRingHom ℝ)) *ᵥ y)
              ((Finite.equivFin V) v)) ≤ 1 := by
        simpa [Matrix.mulVec, dotProduct] using hv
      rw [reindexedEdgeIncMatrix_mulVec_apply (G := G) y v] at hv'
      simpa
        using hv'
    · intro e
      -- Read the `Fin`-coordinate nonnegativity back in native edge coordinates.
      have he : 0 ≤ y ((Finite.equivFin G.edgeSet) e) :=
        hy_nonneg ((Finite.equivFin G.edgeSet) e)
      rw [graphEdgeCoordinateReindex_apply]
      exact he

/-- Reindexing the totally unimodular edge-incidence matrix along the
canonical finite enumerations preserves total unimodularity. -/
private lemma reindexedEdgeIncMatrix_isTotallyUnimodular_of_isBipartite
    (hG : G.IsBipartite) :
    (Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)
      (G.edgeIncMatrix ℤ)).IsTotallyUnimodular := by
  -- Apply the incidence-matrix criterion in native coordinates and transport the TU witness to the `Fin` model.
  have hTU0 : (G.edgeIncMatrix ℤ).IsTotallyUnimodular :=
    (SimpleGraph.edgeIncMatrix_isTotallyUnimodular_iff_isBipartite (G := G)).2 hG
  simpa using hTU0.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet)

/-- The incidence-matrix feasible set is integral on a bipartite
graph because its `Fin`-indexed presentation is totally unimodular. -/
private lemma matchingFeasibleSet_isIntegral
    (hG : G.IsBipartite) :
    is_integral {x : G.edgeSet → ℝ | (G.edgeIncMatrix ℝ).mulVec x ≤ 1 ∧ ∀ e, 0 ≤ x e} :=
  by
    let A : Matrix (Fin (Nat.card V)) (Fin (Nat.card G.edgeSet)) ℤ :=
      Matrix.reindex (Finite.equivFin V) (Finite.equivFin G.edgeSet) (G.edgeIncMatrix ℤ)
    let P : Set (Fin (Nat.card G.edgeSet) → ℝ) :=
      nonnegative_matrix_polyhedron A (fun _ : Fin (Nat.card V) ↦ (1 : ℤ))
    have hIntegralP : is_integral P := by
      exact
        nonnegative_matrix_polyhedron_is_integral_of_isTotallyUnimodular A
          (fun _ : Fin (Nat.card V) ↦ (1 : ℤ))
          (reindexedEdgeIncMatrix_isTotallyUnimodular_of_isBipartite (G := G) hG)
    have hIntegralImage :
        is_integral (graphEdgeCoordinateReindex (G := G) '' P) := by
      -- The edge-coordinate equivalence preserves the integer-point owner.
      exact is_integral.image_funCongrLeft
          ((Finite.equivFin G.edgeSet).symm) hIntegralP
    -- Identify the native feasible owner with the image of the `Fin`-indexed polyhedron.
    convert hIntegralImage using 1
    ext x
    constructor
    · intro hx
      refine ⟨graphEdgeCoordinates (G := G) x, ?_, ?_⟩
      · -- Reindex the native feasible point into the `Fin` presentation.
        have hx' :
            graphEdgeCoordinateReindex (G := G) (graphEdgeCoordinates (G := G) x) ∈
              {x : G.edgeSet → ℝ | (G.edgeIncMatrix ℝ).mulVec x ≤ 1 ∧ ∀ e, 0 ≤ x e} := by
          exact (graphEdgeCoordinateReindex_graphEdgeCoordinates (G := G) x).symm ▸ hx
        exact (graphEdgeCoordinateReindex_mem_nonnegativeMatrixPolyhedron_iff (G := G)).1 hx'
      · exact graphEdgeCoordinateReindex_graphEdgeCoordinates (G := G) x
    · rintro ⟨y, hy, rfl⟩
      -- Read the `Fin`-indexed feasibility conditions back in native coordinates.
      exact (graphEdgeCoordinateReindex_mem_nonnegativeMatrixPolyhedron_iff (G := G)).2 hy

/-- The matching-feasible owner `{x | A_G x ≤ 1, x ≥ 0}` is convex. -/
private lemma convex_matchingFeasibleSet :
    Convex ℝ {x : G.edgeSet → ℝ | (G.edgeIncMatrix ℝ).mulVec x ≤ 1 ∧ ∀ e, 0 ≤ x e} := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx_deg, hx_nonneg⟩
  rcases hy with ⟨hy_deg, hy_nonneg⟩
  refine ⟨?_, ?_⟩
  · intro v
    -- Each row inequality is affine, so convex combinations preserve the upper bound `1`.
    have hmulVec :
        (G.edgeIncMatrix ℝ).mulVec (a • x + b • y) =
          a • (G.edgeIncMatrix ℝ).mulVec x + b • (G.edgeIncMatrix ℝ).mulVec y := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    calc
      ((G.edgeIncMatrix ℝ).mulVec (a • x + b • y)) v =
          a * (((G.edgeIncMatrix ℝ).mulVec x) v) + b * (((G.edgeIncMatrix ℝ).mulVec y) v) := by
            simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hmulVec v
      _ ≤ a * 1 + b * 1 := by
            have hxa : a * (((G.edgeIncMatrix ℝ).mulVec x) v) ≤ a * 1 :=
              mul_le_mul_of_nonneg_left (hx_deg v) ha
            have hyb : b * (((G.edgeIncMatrix ℝ).mulVec y) v) ≤ b * 1 :=
              mul_le_mul_of_nonneg_left (hy_deg v) hb
            exact add_le_add hxa hyb
      _ = 1 := by
            nlinarith
  · intro e
    -- Coordinatewise nonnegativity is preserved by convex combinations.
    have hx' := hx_nonneg e
    have hy' := hy_nonneg e
    have hcoord : (a • x + b • y) e = a * x e + b * y e := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hcoord]
    nlinarith

/-- The perfect-feasible owner `{x | A_G x = 1, x ≥ 0}` is convex. -/
private lemma convex_perfectFeasibleSet :
    Convex ℝ {x : G.edgeSet → ℝ | (G.edgeIncMatrix ℝ).mulVec x = 1 ∧ ∀ e, 0 ≤ x e} := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx_deg, hx_nonneg⟩
  rcases hy with ⟨hy_deg, hy_nonneg⟩
  refine ⟨?_, ?_⟩
  · funext v
    -- The row equations are affine, so the convex combination still gives the all-ones vector.
    have hmulVec :
        (G.edgeIncMatrix ℝ).mulVec (a • x + b • y) =
          a • (G.edgeIncMatrix ℝ).mulVec x + b • (G.edgeIncMatrix ℝ).mulVec y := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hxv : ((G.edgeIncMatrix ℝ).mulVec x) v = 1 := by
      simpa using congrFun hx_deg v
    have hyv : ((G.edgeIncMatrix ℝ).mulVec y) v = 1 := by
      simpa using congrFun hy_deg v
    calc
      ((G.edgeIncMatrix ℝ).mulVec (a • x + b • y)) v =
          a * (((G.edgeIncMatrix ℝ).mulVec x) v) + b * (((G.edgeIncMatrix ℝ).mulVec y) v) := by
            simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hmulVec v
      _ = a * 1 + b * 1 := by
            rw [hxv, hyv]
      _ = 1 := by
            nlinarith
  · intro e
    -- Coordinatewise nonnegativity is preserved exactly as in the matching-feasible owner.
    have hx' := hx_nonneg e
    have hy' := hy_nonneg e
    have hcoord : (a • x + b • y) e = a * x e + b * y e := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hcoord]
    nlinarith

/-- The incidence vector of a matching satisfies the bipartite
incidence-matrix feasibility inequalities. -/
private lemma subgraphIncidenceVector_mem_matchingFeasibleSet_of_isMatching
    {M : G.Subgraph} (hM : M.IsMatching) :
    M.edgeIncidenceVector ℝ ∈
      {x : G.edgeSet → ℝ | (G.edgeIncMatrix ℝ).mulVec x ≤ 1 ∧ ∀ e, 0 ≤ x e} := by
  refine ⟨?_, M.edgeIncidenceVector_nonneg⟩
  intro v
  -- Matching incidence sums are exactly the row bounds `A_G x ≤ 1`.
  simpa [edgeIncMatrix_mulVec_apply (G := G) (x := M.edgeIncidenceVector ℝ) v] using
    Subgraph.IsMatching.edgeIncidenceSum_le_one (G := G) hM v

/-- The incidence vector of a perfect matching satisfies the
incidence-matrix equality formulation. -/
private lemma perfectMatching_incidenceVector_mem_feasible
    {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    M.edgeIncidenceVector ℝ ∈
      {x : G.edgeSet → ℝ | (G.edgeIncMatrix ℝ).mulVec x = 1 ∧ ∀ e, 0 ≤ x e} := by
  refine ⟨?_, M.edgeIncidenceVector_nonneg⟩
  funext v
  -- Perfect matching incidence sums give the row equalities `A_G x = 1`.
  simpa [edgeIncMatrix_mulVec_apply (G := G) (x := M.edgeIncidenceVector ℝ) v] using
    Subgraph.IsPerfectMatching.edgeIncidenceSum_eq_one (G := G) hM v

/-- If `G` is bipartite, then the matching polytope of `G` is the set
`{x ∈ ℝ^E : A_G x ≤ 1, x ≥ 0}`. -/
theorem matchingIncidencePolytope_eq_setOf_mulVec_le_one
    (hG : G.IsBipartite) :
    matchingIncidencePolytope G = {x | (G.edgeIncMatrix ℝ).mulVec x ≤ 1 ∧ ∀ e, 0 ≤ x e} :=
  by
    let F : Set (G.edgeSet → ℝ) := {x | (G.edgeIncMatrix ℝ).mulVec x ≤ 1 ∧ ∀ e, 0 ≤ x e}
    apply le_antisymm
    · rw [SimpleGraph.matchingIncidencePolytope]
      -- The matching generators already satisfy the incidence-matrix formulation, so the whole
      -- convex hull stays inside the feasible owner.
      refine convexHull_min ?_ (convex_matchingFeasibleSet (G := G))
      intro x hx
      rcases hx with ⟨M, hM, rfl⟩
      exact subgraphIncidenceVector_mem_matchingFeasibleSet_of_isMatching (G := G) hM
    · intro x hx
      have hIntegral : is_integral F := by
        simpa [F] using matchingFeasibleSet_isIntegral (G := G) hG
      rw [is_integral_iff] at hIntegral
      have hxHull :
          x ∈ convexHull ℝ (F ∩ Set.range (fun z : G.edgeSet → ℤ ↦ Int.cast ∘ z)) := by
        rw [← hIntegral]
        exact hx
      have hIntegerSubset :
          F ∩ Set.range (fun z : G.edgeSet → ℤ ↦ Int.cast ∘ z) ⊆ matchingIncidencePolytope G := by
        intro y hy
        rcases hy with ⟨hyF, hyInt⟩
        exact integerPoint_mem_matchingPolytope_of_nonneg_mulVec_le_one
          (G := G) hyF.1 hyF.2 hyInt
      -- Once the feasible owner is the convex hull of its integer points, the reconstructed
      -- matching generators give the reverse inclusion.
      exact (convexHull_min hIntegerSubset (convex_convexHull ℝ _)) hxHull

/-- If `G` is bipartite, then the perfect matching polytope of `G` is the set
`{x ∈ ℝ^E : A_G x = 1, x ≥ 0}`. -/
theorem perfectMatchingPolytope_eq_setOf_mulVec_eq_one
    (hG : G.IsBipartite) :
    perfectMatchingPolytope G = {x | (G.edgeIncMatrix ℝ).mulVec x = 1 ∧ ∀ e, 0 ≤ x e} :=
  by
    apply le_antisymm
    · rw [SimpleGraph.perfectMatchingPolytope]
      -- Perfect matching generators satisfy the equality formulation vertexwise.
      refine convexHull_min ?_ (convex_perfectFeasibleSet (G := G))
      intro x hx
      rcases hx with ⟨M, hM, rfl⟩
      exact perfectMatching_incidenceVector_mem_feasible (G := G) hM
    · intro x hx
      have hxPerfect : x ∈ perfectMatchingConstraintSet G := by
        rw [perfectMatchingConstraintSet_eq_setOf_mulVec_eq_one (G := G) hG]
        exact hx
      have hxMatching : x ∈ matchingIncidencePolytope G := by
        have hx_deg_le : ∀ v : V, ((G.edgeIncMatrix ℝ).mulVec x) v ≤ 1 := by
          intro v
          simpa using le_of_eq (congrFun hx.1 v)
        rw [matchingIncidencePolytope_eq_setOf_mulVec_le_one (G := G) hG]
        exact ⟨hx_deg_le, hx.2⟩
      -- Rewrite through the perfect-constraint owner, then upgrade the matching decomposition.
      exact
        mem_perfectMatchingPolytope_of_mem_matching_and_constraints
          (G := G) hxMatching hxPerfect

end SimpleGraph
