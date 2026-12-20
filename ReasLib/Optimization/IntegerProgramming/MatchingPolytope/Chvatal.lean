/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.IncidenceSums
public import ReasLib.Optimization.Constraints.ValidInequality
public import ReasLib.Optimization.IntegerProgramming.MatchingPolytope
import ReasLib.Combinatorics.SimpleGraph.Bipartite
import ReasLib.Combinatorics.SimpleGraph.CycleOrPath
import ReasLib.Optimization.IntegerProgramming.MatchingPolytope.Bipartite
import ReasLib.Optimization.IntegerProgramming.MatchingPolytope.Edmonds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chvátal rank of the matching degree system

Rounding nonnegative combinations of degree and nonnegativity constraints
produces the odd-set blossom inequalities. One Chvátal closure of the degree
relaxation therefore gives the matching polytope.

The degree system has rank zero for bipartite graphs and rank one for
nonbipartite graphs. In the latter case, assigning weight one half to the
edges of an odd cycle gives a point that satisfies the degree constraints
and violates a blossom inequality.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.7.
-/

public section

noncomputable section

open scoped BigOperators Classical Matrix

namespace SimpleGraph

universe u

section

variable {V : Type u}

/-- The right-hand side of the blossom inequality associated with the vertex set `U`. -/
@[expose] def blossomRhs (U : Set V) : ℝ :=
  ((U.ncard : ℝ) - 1) / 2

/-- `blossomRhs U` is the displayed value `( |U| - 1 ) / 2`. -/
theorem blossomRhs_eq
    (U : Set V) :
    blossomRhs U = ((U.ncard : ℝ) - 1) / 2 := rfl

end

variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- The degree-system relaxation
`{x ∈ ℝ^E | ∑_{e ∈ δ(v)} x_e ≤ 1 for all v, x ≥ 0}` of the matching polytope. -/
@[expose] def matchingDegreeConstraintSet : Set (G.edgeSet → ℝ) :=
  {x |
    (∀ v : V, (incidentEdgeFinset G v).sum x ≤ 1) ∧
      ∀ e, 0 ≤ x e}

/-- Membership in `matchingDegreeConstraintSet G` means satisfying the degree inequalities and
the nonnegativity constraints. -/
theorem mem_matchingDegreeConstraintSet_iff
    {x : G.edgeSet → ℝ} :
    x ∈ matchingDegreeConstraintSet G ↔
      (∀ v : V, (incidentEdgeFinset G v).sum x ≤ 1) ∧
        ∀ e, 0 ≤ x e := Iff.rfl

/-- The coefficient vector of the blossom inequality associated with the vertex set `U`. -/
@[expose] def blossomVector (U : Set V) : G.edgeSet → ℝ :=
  fun e ↦ if e ∈ (G.inducedEdgeCoordFinset U) then 1 else 0

/-- `blossomVector G U` is `1` on the induced-edge coordinates `(G.inducedEdgeCoordFinset U)` and `0` elsewhere. -/
theorem blossomVector_apply
    (U : Set V) (e : G.edgeSet) :
    blossomVector G U e = if e ∈ (G.inducedEdgeCoordFinset U) then 1 else 0 := by
  rfl

/-- The aggregated left-hand-side coefficient of an edge under row multipliers `u` on the degree
constraints and slack multipliers `v` on the nonnegativity constraints. -/
private def matchingDegreeChvatalCoeff
    (u : V → ℝ) (v : G.edgeSet → ℝ) : G.edgeSet → ℝ :=
  fun e ↦
    (Finset.univ.filter fun w : V ↦ e ∈ incidentEdgeFinset G w).sum u - v e

/-- A Chvátal inequality for the matching degree system is obtained from nonnegative row
multipliers on the degree inequalities together with nonnegative slack multipliers on the
nonnegativity constraints, with integral aggregate edge coefficients. -/
def IsMatchingDegreeSystemChvatalInequality
    (c : G.edgeSet → ℝ) (β : ℝ) : Prop :=
  ∃ u : V → ℝ, ∃ v : G.edgeSet → ℝ,
    (∀ w, 0 ≤ u w) ∧
      (∀ e, 0 ≤ v e) ∧
        (∀ e, ∃ z : ℤ, matchingDegreeChvatalCoeff G u v e = (z : ℝ)) ∧
          c = matchingDegreeChvatalCoeff G u v ∧
            β = (Int.floor (∑ w, u w) : ℝ)

/-- `IsMatchingDegreeSystemChvatalInequality G c β` unfolds to existence of nonnegative row and
slack multipliers whose aggregate coefficients are integral and equal to `c`, with right-hand side
`β`. -/
theorem isMatchingDegreeSystemChvatalInequality_iff
    (c : G.edgeSet → ℝ) (β : ℝ) :
    IsMatchingDegreeSystemChvatalInequality G c β ↔
      ∃ u : V → ℝ, ∃ v : G.edgeSet → ℝ,
        (∀ w, 0 ≤ u w) ∧
          (∀ e, 0 ≤ v e) ∧
            (∀ e, ∃ z : ℤ,
              (Finset.univ.filter fun w : V ↦ e ∈ incidentEdgeFinset G w).sum u - v e = (z : ℝ)) ∧
              (∀ e,
                c e =
                  (Finset.univ.filter fun w : V ↦ e ∈ incidentEdgeFinset G w).sum u - v e) ∧
                β = (Int.floor (∑ w, u w) : ℝ) := by
  constructor
  · rintro ⟨u, v, hu, hv, hint, hc, hβ⟩
    refine ⟨u, v, hu, hv, ?_, ?_, hβ⟩
    · intro e
      rcases hint e with ⟨z, hz⟩
      exact ⟨z, by simpa [matchingDegreeChvatalCoeff] using hz⟩
    · intro e
      exact by simpa [matchingDegreeChvatalCoeff] using congrArg (fun f ↦ f e) hc
  · rintro ⟨u, v, hu, hv, hint, hc, hβ⟩
    refine ⟨u, v, hu, hv, ?_, ?_, hβ⟩
    · intro e
      rcases hint e with ⟨z, hz⟩
      exact ⟨z, by simpa [matchingDegreeChvatalCoeff] using hz⟩
    · funext e
      exact by simpa [matchingDegreeChvatalCoeff] using hc e

/-- The first Chvátal closure of the matching degree system, represented as the set of points of
the degree relaxation satisfying every Chvátal inequality derived from that system. -/
@[expose] def matchingDegreeChvatalClosure : Set (G.edgeSet → ℝ) :=
  {x | x ∈ matchingDegreeConstraintSet G ∧
      ∀ c : G.edgeSet → ℝ, ∀ β : ℝ,
        IsMatchingDegreeSystemChvatalInequality G c β → c ⬝ᵥ x ≤ β}

/-- Membership in `matchingDegreeChvatalClosure G` means lying in the degree relaxation and
satisfying every Chvátal inequality of that system. -/
theorem mem_matchingDegreeChvatalClosure_iff
    {x : G.edgeSet → ℝ} :
    x ∈ matchingDegreeChvatalClosure G ↔
      x ∈ matchingDegreeConstraintSet G ∧
        ∀ c : G.edgeSet → ℝ, ∀ β : ℝ,
          IsMatchingDegreeSystemChvatalInequality G c β → c ⬝ᵥ x ≤ β := Iff.rfl

/-- The matching degree system has Chvátal rank zero when the original degree relaxation already
equals the matching polytope. -/
@[expose] def matchingDegreeSystemHasChvatalRankZero : Prop :=
  matchingDegreeConstraintSet G = G.matchingIncidencePolytope

/-- `matchingDegreeSystemHasChvatalRankZero G` means that the degree relaxation is already
the matching polytope. -/
theorem matchingDegreeSystemHasChvatalRankZero_iff :
    matchingDegreeSystemHasChvatalRankZero G ↔
      matchingDegreeConstraintSet G = G.matchingIncidencePolytope := Iff.rfl

/-- The matching degree system has Chvátal rank one when one Chvátal closure step yields the
matching polytope, but the original degree relaxation is strictly larger. -/
@[expose] def matchingDegreeSystemHasChvatalRankOne : Prop :=
  matchingDegreeChvatalClosure G = G.matchingIncidencePolytope ∧
    matchingDegreeConstraintSet G ≠ G.matchingIncidencePolytope

/-- `matchingDegreeSystemHasChvatalRankOne G` unfolds to equality after one Chvátal step
together with failure of equality at rank zero. -/
theorem matchingDegreeSystemHasChvatalRankOne_iff :
    matchingDegreeSystemHasChvatalRankOne G ↔
      matchingDegreeChvatalClosure G = G.matchingIncidencePolytope ∧
        matchingDegreeConstraintSet G ≠ G.matchingIncidencePolytope := Iff.rfl

/-- Membership in `matchingDegreeConstraintSet G` is the
incidence-matrix system `A_G x ≤ 1, x ≥ 0`. -/
lemma matchingDegreeConstraintSet_eq_setOf_mulVec_le_one :
    matchingDegreeConstraintSet G = {x | (G.edgeIncMatrix ℝ).mulVec x ≤ 1 ∧ ∀ e, 0 ≤ x e} := by
  ext x
  constructor
  · intro hx
    rcases (mem_matchingDegreeConstraintSet_iff (G := G) (x := x)).1 hx with
      ⟨hx_deg, hx_nonneg⟩
    refine ⟨?_, hx_nonneg⟩
    intro v
    simpa [incidentEdgeFinset_sum_eq_edgeIncMatrix_mulVec (G := G) x v] using hx_deg v
  · rintro ⟨hx_deg, hx_nonneg⟩
    refine (mem_matchingDegreeConstraintSet_iff (G := G) (x := x)).2 ?_
    refine ⟨?_, hx_nonneg⟩
    intro v
    simpa [incidentEdgeFinset_sum_eq_edgeIncMatrix_mulVec (G := G) x v] using hx_deg v

/-- On a bipartite graph the degree relaxation already equals the
matching polytope. -/
private lemma matchingDegreeConstraintSet_eq_matchingPolytope_of_isBipartite
    (hG : G.IsBipartite) :
    matchingDegreeConstraintSet G = G.matchingIncidencePolytope := by
  rw [matchingDegreeConstraintSet_eq_setOf_mulVec_le_one (G := G)]
  exact (SimpleGraph.matchingIncidencePolytope_eq_setOf_mulVec_le_one (G := G) hG).symm

/-- The `0/1` indicator of a finite edge set evaluates under dot product
as the corresponding coordinate sum. -/
private lemma finsetIndicator_dot_eq_sum
    (S : Finset G.edgeSet) (x : G.edgeSet → ℝ) :
    (fun e : G.edgeSet ↦ if e ∈ S then (1 : ℝ) else 0) ⬝ᵥ x = S.sum x := by
  -- Expand the dot product and discard the coordinates outside `S`.
  rw [dotProduct]
  calc
    ∑ e : G.edgeSet, (if e ∈ S then (1 : ℝ) else 0) * x e =
        ∑ e : G.edgeSet, if e ∈ S then x e else 0 := by
          refine Finset.sum_congr rfl ?_
          intro e he
          by_cases h : e ∈ S
          · simp [h]
          · simp [h]
    _ = S.sum x := by
          simpa using
            (Finset.sum_filter
              (s := (Finset.univ : Finset G.edgeSet))
              (p := fun e : G.edgeSet ↦ e ∈ S)
              (f := x)).symm

/-- The blossom coefficient vector sums exactly the coordinates indexed by
`(G.inducedEdgeCoordFinset U)`. -/
lemma blossomVector_dot_eq_inducedEdgeSum
    (U : Set V) (x : G.edgeSet → ℝ) :
    blossomVector G U ⬝ᵥ x = ((G.inducedEdgeCoordFinset U)).sum x :=
  finsetIndicator_dot_eq_sum G (G.inducedEdgeCoordFinset U) x

/-- The endpoint finset of an edge-coordinate is the unordered pair of
its canonical `Sym2.out` endpoints. -/
private lemma edgeToFinset_eq_pair
    (e : G.edgeSet) :
    ((e : Sym2 V).toFinset) = {e.1.out.1, e.1.out.2} := by
  -- Rewrite the edge through its canonical endpoint presentation.
  calc
    ((e : Sym2 V).toFinset) = (s(e.1.out.1, e.1.out.2)).toFinset := by
      simpa [e.1.out_eq]
    _ = {e.1.out.1, e.1.out.2} := Sym2.toFinset_mk_eq

/-- The vertices incident to an edge-coordinate `e` are exactly the two
canonical endpoints of `e`. -/
private lemma incidentVertexFinset_eq_edgeToFinset
    (e : G.edgeSet) :
    (Finset.univ.filter fun w : V ↦ e ∈ incidentEdgeFinset G w) = (e : Sym2 V).toFinset := by
  -- Both finsets encode the same vertex-membership predicate `w ∈ (e : Sym2 V)`.
  ext w
  simp [mem_incidentEdgeFinset_iff, SimpleGraph.edge_mem_incidenceSet_iff]

/-- The full matching constraints imply the degree relaxation by discarding the odd-set inequalities. -/
private lemma matchingConstraintSet_subset_matchingDegreeConstraintSet :
    G.matchingConstraintSet ⊆ matchingDegreeConstraintSet G := by
  intro x hx
  rcases (SimpleGraph.mem_matchingConstraintSet_iff (G := G) (x := x)).1 hx with
    ⟨hx_nonneg, hx_deg, -⟩
  refine (mem_matchingDegreeConstraintSet_iff (G := G) (x := x)).2 ?_
  refine ⟨?_, hx_nonneg⟩
  intro v
  rw [← incidenceFilter_sum_eq_incidentEdgeFinset_sum (G := G) x v]
  exact hx_deg v

/-- Every point of `G.matchingIncidencePolytope` lies in the degree relaxation. -/
private lemma matchingPolytope_subset_matchingDegreeConstraintSet :
    G.matchingIncidencePolytope ⊆ matchingDegreeConstraintSet G := by
  intro x hx
  have hx' : x ∈ G.matchingConstraintSet := by
    rw [← matchingPolytope_eq_matchingConstraintSet (G := G)]
    exact hx
  exact matchingConstraintSet_subset_matchingDegreeConstraintSet (G := G) hx'

/-- The aggregated coefficient vector attached to multipliers `u` and
`v` is `u ᵥ* A_G - v`. -/
private lemma matchingDegreeChvatalCoeff_eq_vecMul_sub
    (u : V → ℝ) (v : G.edgeSet → ℝ) :
    matchingDegreeChvatalCoeff G u v = u ᵥ* (G.edgeIncMatrix ℝ) - v := by
  funext e
  -- Expand the column of `A_G`; its nonzero entries are exactly the endpoints incident to `e`.
  rw [Pi.sub_apply]
  simp [matchingDegreeChvatalCoeff, Matrix.vecMul, dotProduct]
  calc
    (Finset.univ.filter fun w : V ↦ e ∈ incidentEdgeFinset G w).sum u =
        ∑ x : V, if e ∈ incidentEdgeFinset G x then u x else 0 := by
          rw [Finset.sum_filter]
    _ = ∑ x : V, u x * G.incMatrix ℝ x (e : Sym2 V) := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          by_cases hinc : (e : Sym2 V) ∈ G.incidenceSet x
          · have hmem : e ∈ incidentEdgeFinset G x := by
              simpa [mem_incidentEdgeFinset_iff, SimpleGraph.edge_mem_incidenceSet_iff] using hinc
            simp [hmem, G.incMatrix_of_mem_incidenceSet (R := ℝ) hinc]
          · have hmem : e ∉ incidentEdgeFinset G x := by
              simpa [mem_incidentEdgeFinset_iff, SimpleGraph.edge_mem_incidenceSet_iff] using hinc
            simp [hmem, G.incMatrix_of_notMem_incidenceSet (R := ℝ) hinc]

/-- Every matching incidence vector already satisfies the degree-system
relaxation `∑_{e ∈ δ(v)} x_e ≤ 1, x ≥ 0`. -/
private lemma subgraphIncidenceVector_mem_matchingDegreeConstraintSet_of_isMatching
    {M : G.Subgraph} (hM : M.IsMatching) :
    M.edgeIncidenceVector ℝ ∈ matchingDegreeConstraintSet G := by
  refine (mem_matchingDegreeConstraintSet_iff
    (G := G) (x := M.edgeIncidenceVector ℝ)).2 ?_
  refine ⟨?_, ?_⟩
  · intro v
    rw [← incidenceFilter_sum_eq_incidentEdgeFinset_sum (G := G)]
    exact Subgraph.IsMatching.edgeIncidenceSum_le_one G hM v
  · intro e
    -- Each edge coordinate of an incidence vector is a `0/1` indicator.
    by_cases he : e.1 ∈ M.edgeSet
    · simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, he]
    · simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, he]

/-- Every matching generator satisfies each Chvátal inequality derived
from the degree system. -/
private lemma matchingDegreeSystemChvatalInequality_valid_onMatchingGenerator
    {c : G.edgeSet → ℝ} {β : ℝ}
    (hchv : IsMatchingDegreeSystemChvatalInequality G c β)
    {M : G.Subgraph} (hM : M.IsMatching) :
    c ⬝ᵥ M.edgeIncidenceVector ℝ ≤ β := by
  rcases hchv with ⟨u, v, hu, hv, hint, rfl, rfl⟩
  let y : G.edgeSet → ℝ := M.edgeIncidenceVector ℝ
  have hy_deg : y ∈ matchingDegreeConstraintSet G := by
    -- Work directly with the matching generator instead of routing through the unresolved
    -- matching-polytope / matching-constraint bridge.
    simpa [y] using
      subgraphIncidenceVector_mem_matchingDegreeConstraintSet_of_isMatching (G := G) hM
  rcases (mem_matchingDegreeConstraintSet_iff (G := G) (x := y)).1 hy_deg with
    ⟨hy_row, hy_nonneg⟩
  have hdot_nonneg : 0 ≤ v ⬝ᵥ y := by
    rw [dotProduct]
    refine Finset.sum_nonneg ?_
    intro e he
    exact mul_nonneg (hv e) (hy_nonneg e)
  have hupper :
      matchingDegreeChvatalCoeff G u v ⬝ᵥ y ≤ ∑ w : V, u w := by
    calc
      matchingDegreeChvatalCoeff G u v ⬝ᵥ y
          = u ⬝ᵥ ((G.edgeIncMatrix ℝ).mulVec y) - v ⬝ᵥ y := by
              rw [matchingDegreeChvatalCoeff_eq_vecMul_sub (G := G) u v]
              rw [sub_dotProduct, Matrix.dotProduct_mulVec]
      _ ≤ u ⬝ᵥ (1 : V → ℝ) := by
            have hrow_le :
                u ⬝ᵥ ((G.edgeIncMatrix ℝ).mulVec y) ≤ u ⬝ᵥ (1 : V → ℝ) := by
              refine dotProduct_le_dotProduct_of_nonneg_left ?_ hu
              intro w
              simpa [incidentEdgeFinset_sum_eq_edgeIncMatrix_mulVec (G := G) y w] using hy_row w
            linarith
      _ = ∑ w : V, u w := by
            simp [dotProduct]
  have hterm_int :
      ∀ e : G.edgeSet, ∃ z : ℤ, matchingDegreeChvatalCoeff G u v e * y e = (z : ℝ) := by
    intro e
    rcases hint e with ⟨z, hz⟩
    by_cases he : e.1 ∈ M.edgeSet
    · refine ⟨z, ?_⟩
      simp [y, SimpleGraph.Subgraph.edgeIncidenceVector_apply, he, hz]
    · refine ⟨0, ?_⟩
      simp [y, SimpleGraph.Subgraph.edgeIncidenceVector_apply, he]
  choose z hz using hterm_int
  have hdot_int :
      ∃ z' : ℤ, matchingDegreeChvatalCoeff G u v ⬝ᵥ y = (z' : ℝ) := by
    refine ⟨∑ e, z e, ?_⟩
    simp [dotProduct, hz]
  rcases hdot_int with ⟨z', hz'⟩
  have hz'_floor : z' ≤ Int.floor (∑ w : V, u w) := by
    exact Int.le_floor.mpr (by simpa [hz'] using hupper)
  have hz'_real : (z' : ℝ) ≤ (Int.floor (∑ w : V, u w) : ℝ) := by
    exact_mod_cast hz'_floor
  rw [hz']
  exact hz'_real

/-- For every odd vertex set `U`, the blossom inequality
`∑_{e ∈ E(U)} x_e ≤ (|U| - 1)/2` is a Chvátal inequality for the degree system
`∑_{e ∈ δ(v)} x_e ≤ 1` together with `x ≥ 0`. -/
theorem blossom_isMatchingDegreeSystemChvatalInequality
    (U : Set V) (hUodd : Odd U.ncard) :
    IsMatchingDegreeSystemChvatalInequality G (blossomVector G U) (blossomRhs U) := by
  let u : V → ℝ := fun w ↦ if w ∈ U then (1 / 2 : ℝ) else 0
  let v : G.edgeSet → ℝ := fun e ↦
    (Finset.univ.filter fun w : V ↦ e ∈ incidentEdgeFinset G w).sum u - blossomVector G U e
  have hu_nonneg : ∀ w, 0 ≤ u w := by
    intro w
    -- The degree multipliers are exactly the nonnegative half-indicators of `U`.
    by_cases hw : w ∈ U <;> simp [u, hw]
  have hv_nonneg : ∀ e, 0 ≤ v e := by
    intro e
    have hne : e.1.out.1 ≠ e.1.out.2 := by
      have hadj : G.Adj e.1.out.1 e.1.out.2 := by
        have he : s(e.1.out.1, e.1.out.2) ∈ G.edgeSet := by
          simpa [e.1.out_eq] using e.prop
        exact (SimpleGraph.mem_edgeSet (G := G) (v := e.1.out.1) (w := e.1.out.2)).1 he
      exact G.ne_of_adj hadj
    by_cases heU : e ∈ (G.inducedEdgeCoordFinset U)
    · have hEnds : e.1.out.1 ∈ U ∧ e.1.out.2 ∈ U :=
        (mem_inducedEdgeFinset_endpoints_iff (G := G) U e).1 heU
      have hsum_eq_one :
          (Finset.univ.filter fun w : V ↦ e ∈ incidentEdgeFinset G w).sum u = 1 := by
        -- On an induced edge, both canonical endpoints contribute `1/2`.
        rw [incidentVertexFinset_eq_edgeToFinset (G := G) e, edgeToFinset_eq_pair (G := G) e]
        norm_num [u, hne, hEnds.1, hEnds.2]
      -- The chosen slack vanishes on induced edges because the aggregate coefficient is already `1`.
      simp [v, blossomVector, heU, hsum_eq_one]
    · have hsum_nonneg :
          0 ≤ (Finset.univ.filter fun w : V ↦ e ∈ incidentEdgeFinset G w).sum u := by
        -- Outside the induced-edge case, the blossom coefficient is `0`, so nonnegativity comes
        -- from summing nonnegative endpoint weights.
        rw [incidentVertexFinset_eq_edgeToFinset (G := G) e, edgeToFinset_eq_pair (G := G) e]
        by_cases h₁ : e.1.out.1 ∈ U <;> by_cases h₂ : e.1.out.2 ∈ U <;> simp [u, hne, h₁, h₂]
      have hblossom : blossomVector G U e = 0 := by
        simp [blossomVector, heU]
      -- Here the slack equals the nonnegative endpoint-weight sum itself.
      simp [v, hblossom, hsum_nonneg]
  have hcoeff :
      matchingDegreeChvatalCoeff G u v = blossomVector G U := by
    funext e
    -- The slack was chosen precisely to turn the half-degree combination into the blossom vector.
    simp [matchingDegreeChvatalCoeff, v]
  have hsum_u :
      ∑ w : V, u w = (U.ncard : ℝ) / 2 := by
    have hUfinite : U.Finite := Set.toFinite U
    have hUfinset : (Finset.univ.filter fun w : V ↦ w ∈ U) = hUfinite.toFinset := by
      ext w
      simp
    -- Summing the half-indicator of `U` counts exactly `|U| / 2`.
    calc
      ∑ w : V, u w = (Finset.univ.filter fun w : V ↦ w ∈ U).sum (fun _ ↦ (1 / 2 : ℝ)) := by
        rw [Finset.sum_filter]
      _ = (hUfinite.toFinset.card : ℝ) * (1 / 2 : ℝ) := by
        rw [hUfinset]
        simp
      _ = (U.ncard : ℝ) / 2 := by
        have hcard : hUfinite.toFinset.card = U.ncard :=
          (Set.ncard_eq_toFinset_card U hUfinite).symm
        rw [show (U.ncard : ℝ) / 2 = (U.ncard : ℝ) * (1 / 2 : ℝ) by ring]
        exact congrArg (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ)) hcard
  rcases hUodd with ⟨k, hk⟩
  refine (isMatchingDegreeSystemChvatalInequality_iff
    (G := G) (c := blossomVector G U) (β := blossomRhs U)).2 ?_
  refine ⟨u, v, hu_nonneg, hv_nonneg, ?_, ?_, ?_⟩
  · intro e
    refine ⟨if e ∈ (G.inducedEdgeCoordFinset U) then 1 else 0, ?_⟩
    -- The aggregate coefficient is exactly the `0/1` blossom coefficient on each edge.
    simpa [blossomVector] using! congrArg (fun f ↦ f e) hcoeff
  · intro e
    -- Read the coefficient identity pointwise.
    simpa using! (congrArg (fun f ↦ f e) hcoeff).symm
  · -- The right-hand side is the floor of the half-size sum, i.e. `( |U| - 1 ) / 2` for odd `U`.
    rw [hsum_u, blossomRhs, hk]
    have hhalf : ((((2 * k + 1 : ℕ) : ℝ) / 2)) = (1 / 2 : ℝ) + k := by
      norm_num [Nat.cast_add, Nat.cast_mul]
      ring
    rw [hhalf, Int.floor_add_natCast]
    norm_num

/-- Every point of `G.matchingIncidencePolytope` lies in the first Chvátal
closure of the degree system because the closure cuts are valid on the matching generators. -/
private lemma matchingPolytope_subset_matchingDegreeChvatalClosure :
    G.matchingIncidencePolytope ⊆ matchingDegreeChvatalClosure G := by
  intro x hx
  refine (mem_matchingDegreeChvatalClosure_iff (G := G) (x := x)).2 ?_
  refine ⟨matchingPolytope_subset_matchingDegreeConstraintSet (G := G) hx, ?_⟩
  intro c β hchv
  rw [SimpleGraph.matchingIncidencePolytope, mem_convexHull_iff_exists_fintype] at hx
  rcases hx with ⟨ι, _, w, z, hw_nonneg, hw_sum, hz, rfl⟩
  have hzvalid : ∀ i, c ⬝ᵥ z i ≤ β := by
    intro i
    rcases hz i with ⟨M, hM, hzEq⟩
    rw [hzEq]
    exact matchingDegreeSystemChvatalInequality_valid_onMatchingGenerator
      (G := G) hchv hM
  calc
    c ⬝ᵥ ∑ i, w i • z i = ∑ i, w i * (c ⬝ᵥ z i) := by
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      simpa [smul_eq_mul] using dotProduct_smul c (w i) (z i)
    _ ≤ ∑ i, w i * β := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact mul_le_mul_of_nonneg_left (hzvalid i) (hw_nonneg i)
    _ = β * ∑ i, w i := by
          simpa [mul_comm] using
            (Finset.mul_sum (s := (Finset.univ : Finset ι)) (a := β) (f := fun i ↦ w i)).symm
    _ = β := by
          rw [hw_sum, mul_one]

/-- The Chvátal closure is contained in the matching polytope because
its blossom cuts impose every odd-set inequality in addition to the degree constraints. -/
private lemma matchingDegreeChvatalClosure_subset_matchingPolytope :
    matchingDegreeChvatalClosure G ⊆ G.matchingIncidencePolytope := by
  intro x hx
  rcases (mem_matchingDegreeChvatalClosure_iff (G := G) (x := x)).1 hx with ⟨hx_deg, hx_cuts⟩
  have hx_match : x ∈ G.matchingConstraintSet := by
    rcases (mem_matchingDegreeConstraintSet_iff (G := G) (x := x)).1 hx_deg with
      ⟨hx_row, hx_nonneg⟩
    refine (SimpleGraph.mem_matchingConstraintSet_iff (G := G) (x := x)).2 ?_
    refine ⟨hx_nonneg, ?_, ?_⟩
    · intro v
      rw [incidenceFilter_sum_eq_incidentEdgeFinset_sum (G := G) x v]
      exact hx_row v
    · intro U hUodd
      have hblossom :
          blossomVector G U ⬝ᵥ x ≤ blossomRhs U := by
        exact hx_cuts (blossomVector G U) (blossomRhs U)
          (blossom_isMatchingDegreeSystemChvatalInequality (G := G) U hUodd)
      simpa [blossomVector_dot_eq_inducedEdgeSum (G := G) U x] using! hblossom
  rw [matchingPolytope_eq_matchingConstraintSet (G := G)]
  exact hx_match

/-- Every Chvátal inequality derived from the matching degree system is
valid on `G.matchingIncidencePolytope`. -/
lemma IsMatchingDegreeSystemChvatalInequality.isValid
    {c : G.edgeSet → ℝ} {β : ℝ}
    (hchv : IsMatchingDegreeSystemChvatalInequality G c β) :
    is_valid_inequality G.matchingIncidencePolytope c β := by
  rw [is_valid_inequality_iff]
  intro x hx
  -- Every point of the matching polytope already lies in the first Chvátal closure.
  have hxClosure :
      x ∈ matchingDegreeChvatalClosure G :=
    matchingPolytope_subset_matchingDegreeChvatalClosure (G := G) hx
  -- The closure definition then applies the requested derived inequality at `x`.
  exact (mem_matchingDegreeChvatalClosure_iff (G := G) (x := x)).1 hxClosure |>.2 c β hchv

/-- Summing the ambient incident-edge coordinates of a subgraph
incidence vector counts the degree in that subgraph. -/
private lemma incidentIncidenceSum_eq_degree
    (H : G.Subgraph) (v : V) :
    (incidentEdgeFinset G v).sum (H.edgeIncidenceVector ℝ) = H.degree v := by
  classical
  let incidentInH : Finset G.edgeSet :=
    (incidentEdgeFinset G v).filter fun e ↦ e.1 ∈ H.edgeSet
  have hsum :
      (incidentEdgeFinset G v).sum (H.edgeIncidenceVector ℝ) =
        (incidentInH.card : ℝ) := by
    calc
      (incidentEdgeFinset G v).sum (H.edgeIncidenceVector ℝ) =
          incidentInH.sum (fun _ ↦ (1 : ℝ)) := by
            change _ = ((incidentEdgeFinset G v).filter
              fun e : G.edgeSet ↦ e.1 ∈ H.edgeSet).sum (fun _ ↦ (1 : ℝ))
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl ?_
            intro e _
            exact SimpleGraph.Subgraph.edgeIncidenceVector_apply ℝ H e
      _ = (incidentInH.card : ℝ) := by
            simp
  let edgeEmbedding : G.edgeSet ↪ Sym2 V :=
    ⟨fun e ↦ (e : Sym2 V), Subtype.val_injective⟩
  have hmap :
      Finset.map edgeEmbedding incidentInH = H.spanningCoe.incidenceFinset v := by
    ext e
    constructor
    · intro he
      rcases Finset.mem_map.1 he with ⟨eG, heG, rfl⟩
      rcases Finset.mem_filter.1 heG with ⟨hinc, hedgeH⟩
      rw [SimpleGraph.mem_incidenceFinset]
      exact ⟨by simpa using! hedgeH,
        (mem_incidentEdgeFinset_iff (G := G) (v := v) (e := eG)).1 hinc⟩
    · intro he
      rw [SimpleGraph.mem_incidenceFinset] at he
      rcases he with ⟨hedgeH, hv⟩
      let eG : G.edgeSet := ⟨e, H.edgeSet_subset hedgeH⟩
      refine Finset.mem_map.2 ⟨eG, ?_, rfl⟩
      exact Finset.mem_filter.2
        ⟨(mem_incidentEdgeFinset_iff (G := G) (v := v) (e := eG)).2 hv, by simpa using hedgeH⟩
  have hcardNat : incidentInH.card = H.degree v := by
    calc
      incidentInH.card = (H.spanningCoe.incidenceFinset v).card := by
        simpa using congrArg Finset.card hmap
      _ = H.spanningCoe.degree v := by
        simpa using H.spanningCoe.card_incidenceFinset_eq_degree v
      _ = H.degree v := by
        simpa using (Subgraph.degree_spanningCoe (G' := H) v)
  calc
    (incidentEdgeFinset G v).sum (H.edgeIncidenceVector ℝ) = (incidentInH.card : ℝ) := hsum
    _ = H.degree v := by
          exact congrArg (fun n : ℕ ↦ (n : ℝ)) hcardNat

/-- A nonbipartite graph has a connected component that is already
nonbipartite. -/
private lemma exists_nonbipartite_connectedComponent
    (hG : ¬ G.IsBipartite) :
    ∃ c : G.ConnectedComponent, ¬ c.toSimpleGraph.IsBipartite := by
  by_contra h
  have hcomp : ∀ c : G.ConnectedComponent, c.toSimpleGraph.IsBipartite := by
    intro c
    by_contra hc
    exact h ⟨c, hc⟩
  exact hG (by
    simpa using
      (SimpleGraph.colorable_iff_forall_connectedComponent (G := G) (n := 2)).2 hcomp)

/-- A nonbipartite finite graph contains an odd cycle walk. -/
private lemma existsOddCycleWalk_of_not_isBipartite
    (hG : ¬ G.IsBipartite) :
    ∃ u : V, ∃ p : G.Walk u u, p.IsCycle ∧ Odd p.length := by
  by_contra hNo
  apply hG ((SimpleGraph.isBipartite_iff_no_odd_cycle G).2 ?_)
  intro u p hpCycle hpOdd
  exact hNo ⟨u, p, hpCycle, hpOdd⟩

/-- The half-incidence vector of an odd cycle lies in the degree
relaxation and strictly violates the blossom inequality of its vertex support. -/
lemma halfOddCycleIncidence_spec
    {u : V} {p : G.Walk u u}
    (hpCycle : p.IsCycle) (hpOdd : Odd p.length) :
    let U : Set V := p.toSubgraph.verts
    let x : G.edgeSet → ℝ := fun e ↦ (1 / 2 : ℝ) * p.toSubgraph.edgeIncidenceVector ℝ e
    Odd U.ncard ∧
      x ∈ matchingDegreeConstraintSet G ∧
        blossomRhs U < blossomVector G U ⬝ᵥ x := by
  classical
  let U : Set V := p.toSubgraph.verts
  let x : G.edgeSet → ℝ := fun e ↦ (1 / 2 : ℝ) * p.toSubgraph.edgeIncidenceVector ℝ e
  have hUcard : U.ncard = p.length := (Walk.IsCycle.ncard_verts_toSubgraph_eq_length (G := G) hpCycle)
  have hUodd : Odd U.ncard := by
    simpa [hUcard] using hpOdd
  have hx_mem : x ∈ matchingDegreeConstraintSet G := by
    refine (mem_matchingDegreeConstraintSet_iff (G := G) (x := x)).2 ?_
    refine ⟨?_, ?_⟩
    · intro v
      have hdeg_le_two : p.toSubgraph.degree v ≤ 2 := by
        by_cases hv : v ∈ p.toSubgraph.verts
        · have hvSupport : v ∈ p.support :=
            p.mem_verts_toSubgraph.mp hv
          have hNeighborCard : (p.toSubgraph.neighborSet v).toFinset.card = 2 := by
            simpa [Set.toFinset_card] using
              (SimpleGraph.Walk.IsCycle.ncard_neighborSet_toSubgraph_eq_two
                (p := p) hpCycle hvSupport)
          rw [← SimpleGraph.Subgraph.finset_card_neighborSet_eq_degree
            (G' := p.toSubgraph) (v := v)]
          exact hNeighborCard.le
        · rw [SimpleGraph.Subgraph.degree_of_notMem_verts hv]
          norm_num
      -- The half-incidence vector scales the cycle degrees by `1/2`.
      calc
        (incidentEdgeFinset G v).sum x =
            (1 / 2 : ℝ) * (incidentEdgeFinset G v).sum
              (p.toSubgraph.edgeIncidenceVector ℝ) := by
                simp only [x, Finset.mul_sum]
        _ = (1 / 2 : ℝ) * p.toSubgraph.degree v := by
              rw [incidentIncidenceSum_eq_degree (G := G) p.toSubgraph v]
        _ ≤ (1 / 2 : ℝ) * 2 := by
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg_le_two) (by norm_num)
        _ = 1 := by norm_num
    · intro e
      -- Each coordinate is either `0` or `1/2`.
      by_cases he : e.1 ∈ p.toSubgraph.edgeSet
      · have hmem : e.1 ∈ p.edges := by
          simpa [SimpleGraph.Walk.edgeSet_toSubgraph] using he
        simp [x, SimpleGraph.Subgraph.edgeIncidenceVector_apply, hmem]
      · have hmem : e.1 ∉ p.edges := by
          simpa [SimpleGraph.Walk.edgeSet_toSubgraph] using he
        simp [x, SimpleGraph.Subgraph.edgeIncidenceVector_apply, hmem]
  have hsumIncidence :
      ((G.inducedEdgeCoordFinset U)).sum (p.toSubgraph.edgeIncidenceVector ℝ) =
        Fintype.card p.toSubgraph.edgeSet := by
    have hInduce :
        p.toSubgraph.induce U = p.toSubgraph := by
      simpa [U] using (SimpleGraph.Subgraph.induce_self_verts (G' := p.toSubgraph))
    calc
      ((G.inducedEdgeCoordFinset U)).sum (p.toSubgraph.edgeIncidenceVector ℝ) =
          Fintype.card ((p.toSubgraph.induce U).edgeSet) := by
            simpa only [Set.coe_toFinset] using
              SimpleGraph.Subgraph.sum_edgeIncidenceVector_induced p.toSubgraph U.toFinset
      _ = Fintype.card p.toSubgraph.edgeSet := by
            simpa [hInduce]
  have hdot :
      blossomVector G U ⬝ᵥ x = (Fintype.card p.toSubgraph.edgeSet : ℝ) / 2 := by
    rw [blossomVector_dot_eq_inducedEdgeSum (G := G) U x]
    calc
      ((G.inducedEdgeCoordFinset U)).sum x =
          (1 / 2 : ℝ) * ((G.inducedEdgeCoordFinset U)).sum (p.toSubgraph.edgeIncidenceVector ℝ) := by
            simp only [x, Finset.mul_sum]
      _ = (Fintype.card p.toSubgraph.edgeSet : ℝ) / 2 := by
            rw [hsumIncidence]
            ring
  have hstrict :
      blossomRhs U < blossomVector G U ⬝ᵥ x := by
    have hcard : Fintype.card p.toSubgraph.edgeSet = U.ncard :=
      (Walk.IsCycle.ncard_verts_toSubgraph_eq_card_edgeSet (G := G) hpCycle).symm
    rw [hdot, blossomRhs, hcard]
    linarith
  exact ⟨hUodd, hx_mem, hstrict⟩

/-- On a nonbipartite graph the degree relaxation is strictly larger than
the matching polytope, witnessed by the half-incidence vector of an odd cycle. -/
private lemma matchingDegreeConstraintSet_ne_matchingPolytope_of_not_isBipartite
    (hG : ¬ G.IsBipartite) :
    matchingDegreeConstraintSet G ≠ G.matchingIncidencePolytope := by
  obtain ⟨u, p, hpCycle, hpOdd⟩ := existsOddCycleWalk_of_not_isBipartite (G := G) hG
  let U : Set V := p.toSubgraph.verts
  let x : G.edgeSet → ℝ := fun e ↦ (1 / 2 : ℝ) * p.toSubgraph.edgeIncidenceVector ℝ e
  rcases halfOddCycleIncidence_spec (G := G) hpCycle hpOdd with ⟨hUodd, hx_deg, hstrict⟩
  intro hEq
  have hxMatch : x ∈ G.matchingConstraintSet := by
    -- Transfer the degree-relaxation point through the canonical matching-polytope bridge.
    have hxPoly : x ∈ G.matchingIncidencePolytope := by
      simpa [x, hEq] using hx_deg
    rw [matchingPolytope_eq_matchingConstraintSet (G := G)] at hxPoly
    exact hxPoly
  have hvalid :
      blossomVector G U ⬝ᵥ x ≤ blossomRhs U := by
    simpa [blossomVector_dot_eq_inducedEdgeSum (G := G) U x, blossomRhs] using
      (SimpleGraph.mem_matchingConstraintSet_iff (G := G) (x := x)).1 hxMatch |>.2.2 U hUodd
  linarith

/-- One round of Chvátal cuts from the matching degree system yields the matching
incidence polytope. -/
theorem matchingDegreeChvatalClosure_eq_matchingIncidencePolytope :
    G.matchingDegreeChvatalClosure = G.matchingIncidencePolytope :=
  le_antisymm (matchingDegreeChvatalClosure_subset_matchingPolytope G)
    (matchingPolytope_subset_matchingDegreeChvatalClosure G)

/-- The matching polytope has Chvátal rank zero or one with respect to the
degree-system relaxation `∑_{e ∈ δ(v)} x_e ≤ 1, x ≥ 0`. -/
theorem matchingDegreeSystem_chvatalRank_zero_or_one :
    matchingDegreeSystemHasChvatalRankZero G ∨
      matchingDegreeSystemHasChvatalRankOne G := by
  by_cases hG : G.IsBipartite
  · left
    -- In the bipartite branch, the degree relaxation is already the matching polytope.
    exact matchingDegreeConstraintSet_eq_matchingPolytope_of_isBipartite (G := G) hG
  · right
    refine (matchingDegreeSystemHasChvatalRankOne_iff (G := G)).2 ?_
    refine ⟨?_, ?_⟩
    · exact G.matchingDegreeChvatalClosure_eq_matchingIncidencePolytope
    · exact matchingDegreeConstraintSet_ne_matchingPolytope_of_not_isBipartite (G := G) hG

/-- The matching polytope has Chvátal rank one with respect to the degree
system `∑_{e ∈ δ(v)} x_e ≤ 1, x ≥ 0` if and only if `G` is not bipartite. -/
theorem matchingDegreeSystem_chvatalRank_one_iff_not_isBipartite :
    matchingDegreeSystemHasChvatalRankOne G ↔ ¬ G.IsBipartite := by
  constructor
  · intro hRankOne hG
    rcases (matchingDegreeSystemHasChvatalRankOne_iff (G := G)).1 hRankOne with
      ⟨-, hneq⟩
    exact hneq (matchingDegreeConstraintSet_eq_matchingPolytope_of_isBipartite (G := G) hG)
  · intro hG
    rcases matchingDegreeSystem_chvatalRank_zero_or_one (G := G) with hZero | hOne
    · exfalso
      exact
        (matchingDegreeConstraintSet_ne_matchingPolytope_of_not_isBipartite (G := G) hG)
          ((matchingDegreeSystemHasChvatalRankZero_iff (G := G)).1 hZero)
    · exact hOne

end SimpleGraph
