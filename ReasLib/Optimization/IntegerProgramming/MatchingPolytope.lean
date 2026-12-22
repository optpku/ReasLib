/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.SubgraphIncidence
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Topology
import ReasLib.Optimization.IntegerProgramming.ZeroOneCube
import Mathlib.LinearAlgebra.Pi

/-!
# Matching and perfect matching polytopes

The matching polytope is the convex hull of the edge incidence
vectors of matchings in a graph. Restricting the generators to
perfect matchings gives the perfect matching polytope. The module
also records the incidence vectors of matchings of a specified
cardinality. For a finite graph, every matching incidence vector is
an extreme point of the matching polytope, and the polytope is compact.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Sections 4.4 and 4.12.
-/

public section

noncomputable section

open scoped BigOperators Classical Matrix symmDiff

open ReasLib.Optimization.IntegerProgramming

namespace SimpleGraph

universe u

/-- The matching polytope of `G`, defined as the convex hull of the incidence vectors of the
matchings of `G`. -/
@[expose] def matchingIncidencePolytope {V : Type u} (G : SimpleGraph V) : Set (G.edgeSet → ℝ) :=
  convexHull ℝ {x | ∃ M : G.Subgraph, M.IsMatching ∧ x = (M.edgeIncidenceVector ℝ)}

/-- The perfect matching polytope of `G`, defined as the convex hull of the incidence vectors of
the perfect matchings of `G`. -/
@[expose] def perfectMatchingPolytope {V : Type u} (G : SimpleGraph V) : Set (G.edgeSet → ℝ) :=
  convexHull ℝ {x | ∃ M : G.Subgraph, M.IsPerfectMatching ∧ x = M.edgeIncidenceVector ℝ}

variable {V : Type u} (G : SimpleGraph V)

/-- Evaluating a finite weighted sum of edge vectors at one edge turns
the vector identity into the corresponding scalar identity. -/
private lemma weighted_sum_apply
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → G.edgeSet → ℝ)
    {x : G.edgeSet → ℝ} (hx : ∑ i, w i • z i = x) (e : G.edgeSet) :
    ∑ i, w i * z i e = x e := by
  -- Apply the vector identity at the chosen edge coordinate.
  simpa [Pi.smul_apply, smul_eq_mul] using congrFun hx e

/-- The incidence vector of a matching is a vertex of the matching polytope. -/
theorem Subgraph.edgeIncidenceVector_mem_extremePoints
    [Finite V]
    {M : G.Subgraph} (hM : M.IsMatching) :
    (M.edgeIncidenceVector ℝ) ∈ G.matchingIncidencePolytope.extremePoints ℝ := by
  classical
  let e : G.edgeSet ≃ Fin (Nat.card G.edgeSet) := Finite.equivFin G.edgeSet
  let L : (G.edgeSet → ℝ) ≃ₗ[ℝ] (Fin (Nat.card G.edgeSet) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ e).symm
  let S : Set (Fin (Nat.card G.edgeSet) → ℝ) :=
    L '' {x : G.edgeSet → ℝ | ∃ H : G.Subgraph, H.IsMatching ∧
      x = (H.edgeIncidenceVector ℝ)}
  have hL_apply (x : G.edgeSet → ℝ) (j : Fin (Nat.card G.edgeSet)) :
      L x j = x (e.symm j) := by
    -- This is the inverse evaluation formula for the canonical coordinate reindexing.
    change (LinearEquiv.funCongrLeft ℝ ℝ e).symm x j = x (e.symm j)
    rw [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  have hS_zero_one : S ⊆ zero_one_cube (Nat.card G.edgeSet) := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    rcases hx with ⟨H, hH, rfl⟩
    -- Every reindexed matching-incidence vector is still coordinatewise `0` or `1`.
    rw [mem_zero_one_cube_iff]
    intro j
    by_cases hj : ((e.symm j).1 : Sym2 V) ∈ H.edgeSet
    · right
      rw [hL_apply, Subgraph.edgeIncidenceVector_apply, ite_eq_left hj]
    · left
      rw [hL_apply, Subgraph.edgeIncidenceVector_apply, ite_eq_right hj]
  have hvertex_fin :
      L (M.edgeIncidenceVector ℝ) ∈ (convexHull ℝ S).extremePoints ℝ := by
    -- The `0/1`-vertex theorem identifies the reindexed incidence vector as a vertex.
    rw [← zero_one_set_eq_extremePoints_convexHull hS_zero_one]
    exact ⟨(M.edgeIncidenceVector ℝ), ⟨M, hM, rfl⟩, rfl⟩
  have himage_matchingPolytope :
      L '' G.matchingIncidencePolytope = convexHull ℝ S := by
    -- Linear reindexing commutes with convex hull.
    rw [SimpleGraph.matchingIncidencePolytope]
    simpa only [S, LinearEquiv.coe_coe] using
      L.toLinearMap.image_convexHull
        ({x : G.edgeSet → ℝ | ∃ H : G.Subgraph, H.IsMatching ∧
          x = (H.edgeIncidenceVector ℝ)} : Set (G.edgeSet → ℝ))
  have himage_extreme :
      L '' G.matchingIncidencePolytope.extremePoints ℝ = (convexHull ℝ S).extremePoints ℝ := by
    -- Extreme points are preserved by the coordinate reindexing equivalence.
    rw [image_extremePoints, himage_matchingPolytope]
  have himage_mem :
      L (M.edgeIncidenceVector ℝ) ∈ L '' G.matchingIncidencePolytope.extremePoints ℝ := by
    rw [himage_extreme]
    exact hvertex_fin
  rcases himage_mem with ⟨x, hx, hx_eq⟩
  -- Injectivity of the reindexing equivalence brings the vertex statement back to `G.edgeSet`.
  have hx_native : x = (M.edgeIncidenceVector ℝ) := L.injective hx_eq
  simpa [hx_native] using hx

/-- The incidence vectors of the matchings of `G` with exactly `k` edges. -/
@[expose] def matchingIncidenceSetOfCard (k : ℕ) : Set (G.edgeSet → ℝ) :=
  {x | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k ∧ x = (M.edgeIncidenceVector ℝ)}

/-- Membership in `matchingIncidenceSetOfCard G k` means being the incidence vector of a
matching of `G` with cardinality `k`. -/
lemma mem_matchingIncidenceSetOfCard_iff {k : ℕ} {x : G.edgeSet → ℝ} :
    x ∈ matchingIncidenceSetOfCard G k ↔
      ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k ∧ x = (M.edgeIncidenceVector ℝ) := by
  rfl

/-- The family of matching-incidence generators is finite. -/
private lemma finiteMatchingIncidenceGenerators [Fintype V] :
    (Set.range fun M : {M : G.Subgraph // M.IsMatching} ↦
      (M.1.edgeIncidenceVector ℝ)).Finite := by
  -- The subtype of matchings is finite, so its image under the incidence-vector map is finite.
  exact Set.finite_range _

/-- The matching polytope is compact because it is the convex hull of
the finite family of matching-incidence generators. -/
lemma isCompact_matchingIncidencePolytope [Fintype V] :
    IsCompact G.matchingIncidencePolytope := by
  let matchingGenerators : Set (G.edgeSet → ℝ) :=
    Set.range fun M : {M : G.Subgraph // M.IsMatching} ↦ (M.1.edgeIncidenceVector ℝ)
  have hgenerators :
      {x | ∃ M : G.Subgraph, M.IsMatching ∧ x = (M.edgeIncidenceVector ℝ)} =
        matchingGenerators := by
    ext x
    constructor
    · rintro ⟨M, hM, rfl⟩
      exact ⟨⟨M, hM⟩, rfl⟩
    · rintro ⟨M, rfl⟩
      exact ⟨M.1, M.2, rfl⟩
  -- Rewrite `matchingIncidencePolytope` as the convex hull of a finite range of generators.
  rw [SimpleGraph.matchingIncidencePolytope, hgenerators]
  simpa [matchingGenerators] using
    (finiteMatchingIncidenceGenerators (G := G)).isCompact_convexHull ℝ

end SimpleGraph
