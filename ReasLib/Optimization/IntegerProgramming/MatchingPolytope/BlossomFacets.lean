/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.MatchingPolytope.Chvatal
public import ReasLib.Analysis.Convex.Polyhedral
import ReasLib.Analysis.Normed.CoordinateDual
import ReasLib.Combinatorics.SimpleGraph.Bipartite
import ReasLib.Combinatorics.SimpleGraph.CycleOrPath
import ReasLib.Optimization.Constraints.ExposedFace.IrredundantRow
import ReasLib.Optimization.IntegerProgramming.MatchingPolytope.Edmonds
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blossom facets of the matching polytope

The blossom face for a vertex set is the slice of the matching polytope where its
odd-set inequality holds at equality. The half-incidence vector of an odd cycle
shows that the blossom row for its vertex set is irredundant in the linear
description of the matching polytope. Consequently every nonbipartite graph has
a facet defined by a blossom inequality.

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

variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- The slice of the matching polytope at equality in the blossom inequality for `U`. -/
@[expose] def blossomFace (U : Set V) : Set (G.edgeSet → ℝ) :=
  G.matchingIncidencePolytope ∩ {x : G.edgeSet → ℝ | blossomVector G U ⬝ᵥ x = blossomRhs U}

/-- Membership in `blossomFace G U` means belonging to the matching polytope and meeting the
blossom inequality at equality. -/
theorem mem_blossomFace_iff
    {U : Set V} {x : G.edgeSet → ℝ} :
    x ∈ blossomFace G U ↔
      x ∈ G.matchingIncidencePolytope ∧ blossomVector G U ⬝ᵥ x = blossomRhs U := by
  simp [blossomFace]

/-- Every valid blossom inequality cuts out an exposed blossom face on
the matching polytope. -/
private lemma blossomFace_isExposed
    (U : Set V)
    (hvalid : is_valid_inequality G.matchingIncidencePolytope (blossomVector G U) (blossomRhs U)) :
    IsExposed ℝ G.matchingIncidencePolytope (blossomFace G U) := by
  classical
  rw [is_valid_inequality_iff] at hvalid
  by_cases hface_nonempty : (blossomFace G U).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hface_nonempty
    let l : StrongDual ℝ (G.edgeSet → ℝ) := dotProductStrongDual (G.blossomVector U)
    have hface_eq : blossomFace G U = l.toExposed G.matchingIncidencePolytope := by
      ext x
      constructor
      · intro hx
        rcases (mem_blossomFace_iff (G := G) (U := U) (x := x)).1 hx with ⟨hxP, hxEq⟩
        refine ⟨hxP, ?_⟩
        intro y hyP
        calc
          l y = blossomVector G U ⬝ᵥ y := dotProductStrongDual_apply (G.blossomVector U) y
          _ ≤ blossomRhs U := hvalid hyP
          _ = blossomVector G U ⬝ᵥ x := by simpa [hxEq]
          _ = l x := (dotProductStrongDual_apply (G.blossomVector U) x).symm
      · intro hx
        refine (mem_blossomFace_iff (G := G) (U := U) (x := x)).2 ⟨hx.1, ?_⟩
        have hx₀P : x₀ ∈ G.matchingIncidencePolytope := (mem_blossomFace_iff (G := G) (U := U) (x := x₀)).1 hx₀ |>.1
        have hx₀Eq : blossomVector G U ⬝ᵥ x₀ = blossomRhs U :=
          (mem_blossomFace_iff (G := G) (U := U) (x := x₀)).1 hx₀ |>.2
        have hx_le : l x ≤ l x₀ := by
          calc
            l x = blossomVector G U ⬝ᵥ x := dotProductStrongDual_apply (G.blossomVector U) x
            _ ≤ blossomRhs U := hvalid hx.1
            _ = l x₀ := by
                  simpa [l, dotProductStrongDual_apply (G.blossomVector U) x₀] using hx₀Eq.symm
        have hx_ge : l x₀ ≤ l x := hx.2 x₀ hx₀P
        have hx_eq : l x = l x₀ := le_antisymm hx_le hx_ge
        have hx_eq' : blossomVector G U ⬝ᵥ x = blossomVector G U ⬝ᵥ x₀ := by
          simpa [l, dotProductStrongDual_apply (G.blossomVector U) x, dotProductStrongDual_apply (G.blossomVector U) x₀]
            using hx_eq
        exact hx_eq'.trans hx₀Eq
    rw [hface_eq]
    exact ContinuousLinearMap.toExposed.isExposed
  · rw [Set.not_nonempty_iff_eq_empty.mp hface_nonempty]
    exact isExposed_empty

end

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Reindexing along `Fintype.equivFin G.edgeSet` identifies native
edge-coordinate vectors with `Fin`-indexed vectors. -/
private noncomputable abbrev graphEdgeCoordinateReindex :
    (Fin (Fintype.card G.edgeSet) → ℝ) ≃L[ℝ] (G.edgeSet → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet)).toContinuousLinearEquiv

/-- Evaluating a reindexed `Fin`-vector at an edge recovers the native
edge coordinate. -/
@[simp] private theorem graphEdgeCoordinateReindex_apply
    (y : Fin (Fintype.card G.edgeSet) → ℝ)
    (e : G.edgeSet) :
    graphEdgeCoordinateReindex (G := G) y e = y ((Fintype.equivFin G.edgeSet) e) := by
  -- This is the defining formula of `LinearEquiv.funCongrLeft`.
  rfl

/-- The canonical `Fin`-indexed view of `matchingIncidencePolytope G`. -/
private noncomputable def matchingPolytopeReindexed :
    Set (Fin (Fintype.card G.edgeSet) → ℝ) :=
  (graphEdgeCoordinateReindex (G := G)).symm '' G.matchingIncidencePolytope

/-- Membership in the reindexed matching polytope means that the
corresponding native vector lies in `matchingIncidencePolytope G`. -/
private theorem mem_matchingPolytopeReindexed_iff
    {y : Fin (Fintype.card G.edgeSet) → ℝ} :
    y ∈ matchingPolytopeReindexed (G := G) ↔
      graphEdgeCoordinateReindex (G := G) y ∈ G.matchingIncidencePolytope := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hx
  · intro hy
    exact ⟨graphEdgeCoordinateReindex (G := G) y, hy,
      ContinuousLinearEquiv.symm_apply_apply (graphEdgeCoordinateReindex (G := G)) y⟩

/-- The reindexed blossom face is the image of `blossomFace G U` under
the inverse coordinate reindexing. -/
private noncomputable def matchingPolytopeReindexedBlossomFace
    (U : Set V) :
    Set (Fin (Fintype.card G.edgeSet) → ℝ) :=
  (graphEdgeCoordinateReindex (G := G)).symm '' blossomFace G U

/-- Membership in the reindexed blossom face is equivalent to membership
in the native blossom face after undoing the coordinate reindexing. -/
private theorem mem_matchingPolytopeReindexedBlossomFace_iff
    {U : Set V}
    {y : Fin (Fintype.card G.edgeSet) → ℝ} :
    y ∈ matchingPolytopeReindexedBlossomFace (G := G) U ↔
      graphEdgeCoordinateReindex (G := G) y ∈ blossomFace G U := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hx
  · intro hy
    exact ⟨graphEdgeCoordinateReindex (G := G) y, hy,
      ContinuousLinearEquiv.symm_apply_apply (graphEdgeCoordinateReindex (G := G)) y⟩

/-- The odd-set rows of the matching-constraint presentation are indexed
by odd vertex subsets of `V`. -/
private abbrev MatchingConstraintOddSet :=
  {U : Set V // Odd U.ncard}

/-- The finite row owner for the matching-constraint system consists of
edge nonnegativity rows, vertex degree rows, and odd-set rows. -/
private abbrev MatchingConstraintRow :=
  G.edgeSet ⊕ (V ⊕ MatchingConstraintOddSet (V := V))

/-- The number of rows in the finite matching-constraint presentation. -/
private noncomputable abbrev matchingConstraintRowCount : ℕ :=
  Fintype.card (MatchingConstraintRow (G := G))

/-- The row encoding of the nonnegativity inequality `-x_e ≤ 0`. -/
private abbrev matchingConstraintNonnegRow
    (e : G.edgeSet) : MatchingConstraintRow (G := G) :=
  Sum.inl e

/-- The row encoding of the degree inequality
`∑_{e ∈ δ(v)} x_e ≤ 1`. -/
private abbrev matchingConstraintDegreeRow
    (v : V) : MatchingConstraintRow (G := G) :=
  Sum.inr (Sum.inl v)

/-- The row encoding of the odd-set inequality attached to `U`. -/
private abbrev matchingConstraintOddRow
    (U : MatchingConstraintOddSet (V := V)) : MatchingConstraintRow (G := G) :=
  Sum.inr (Sum.inr U)

/-- The finite matrix presentation of the nonnegativity, degree, and
odd-set inequalities defining `matchingConstraintSet G`. -/
private noncomputable def matchingConstraintMatrix :
    Matrix (Fin (matchingConstraintRowCount (G := G)))
      (Fin (Fintype.card G.edgeSet)) ℝ :=
  fun i j ↦
    let row := (Fintype.equivFin (MatchingConstraintRow (G := G))).symm i
    let e := (Fintype.equivFin G.edgeSet).symm j
    match row with
    | Sum.inl e₀ => if e = e₀ then -1 else 0
    | Sum.inr (Sum.inl v) => if e ∈ incidentEdgeFinset G v then 1 else 0
    | Sum.inr (Sum.inr U) => if e ∈ (G.inducedEdgeCoordFinset U.1) then 1 else 0

/-- The right-hand side of the finite matching-constraint presentation. -/
private noncomputable def matchingConstraintRhs :
    Fin (matchingConstraintRowCount (G := G)) → ℝ :=
  fun i ↦
    match (Fintype.equivFin (MatchingConstraintRow (G := G))).symm i with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr U) => blossomRhs U.1

/-- Reindexing a matrix row back to `G.edgeSet` turns the `Fin`-sum into
the corresponding native edge-coordinate sum. -/
private theorem matchingConstraintRowEvalNative
    (y : Fin (Fintype.card G.edgeSet) → ℝ)
    (row : MatchingConstraintRow (G := G)) :
    (matchingConstraintMatrix (G := G) *ᵥ y)
        ((Fintype.equivFin (MatchingConstraintRow (G := G))) row) =
      ∑ e : G.edgeSet,
        matchingConstraintMatrix (G := G)
            ((Fintype.equivFin (MatchingConstraintRow (G := G))) row)
            ((Fintype.equivFin G.edgeSet) e) *
          graphEdgeCoordinateReindex (G := G) y e := by
  -- Rewrite the `Fin`-indexed matrix row as a native edge-indexed sum.
  rw [Matrix.mulVec, dotProduct]
  symm
  exact Fintype.sum_equiv (Fintype.equivFin G.edgeSet) _ _ fun e ↦ by
    simp [graphEdgeCoordinateReindex_apply]

/-- The nonnegativity row for `e` evaluates to `-x_e`. -/
private theorem matchingConstraintNonnegRowEval
    (y : Fin (Fintype.card G.edgeSet) → ℝ)
    (e : G.edgeSet) :
    (matchingConstraintMatrix (G := G) *ᵥ y)
        ((Fintype.equivFin (MatchingConstraintRow (G := G)))
          (matchingConstraintNonnegRow (G := G) e)) =
      -graphEdgeCoordinateReindex (G := G) y e := by
  -- Only the chosen edge coordinate contributes, with coefficient `-1`.
  rw [matchingConstraintRowEvalNative (G := G) y]
  calc
    ∑ e' : G.edgeSet,
        matchingConstraintMatrix (G := G)
            ((Fintype.equivFin (MatchingConstraintRow (G := G)))
              (matchingConstraintNonnegRow (G := G) e))
            ((Fintype.equivFin G.edgeSet) e') *
          graphEdgeCoordinateReindex (G := G) y e' =
      ∑ e' : G.edgeSet,
        if e' = e then -graphEdgeCoordinateReindex (G := G) y e' else 0 := by
          refine Finset.sum_congr rfl ?_
          intro e' he'
          by_cases hee : e' = e
          · simp [matchingConstraintMatrix, matchingConstraintNonnegRow, hee]
          · simp [matchingConstraintMatrix, matchingConstraintNonnegRow, hee]
    _ = -graphEdgeCoordinateReindex (G := G) y e := by
          rw [Fintype.sum_eq_single e]
          · simp
          · intro e' he'
            simp [he']

/-- The degree row at `v` evaluates to the incident-edge sum. -/
private theorem matchingConstraintDegreeRowEval
    (y : Fin (Fintype.card G.edgeSet) → ℝ)
    (v : V) :
    (matchingConstraintMatrix (G := G) *ᵥ y)
        ((Fintype.equivFin (MatchingConstraintRow (G := G)))
          (matchingConstraintDegreeRow (G := G) v)) =
      (incidentEdgeFinset G v).sum (fun e ↦ graphEdgeCoordinateReindex (G := G) y e) := by
  -- The degree row is the indicator of the incident-edge finset of `v`.
  rw [matchingConstraintRowEvalNative (G := G) y]
  calc
    ∑ e : G.edgeSet,
        matchingConstraintMatrix (G := G)
            ((Fintype.equivFin (MatchingConstraintRow (G := G)))
              (matchingConstraintDegreeRow (G := G) v))
            ((Fintype.equivFin G.edgeSet) e) *
          graphEdgeCoordinateReindex (G := G) y e =
      ∑ e : G.edgeSet,
        if e ∈ incidentEdgeFinset G v then graphEdgeCoordinateReindex (G := G) y e else 0 := by
          refine Finset.sum_congr rfl ?_
          intro e he
          by_cases hinc : e ∈ incidentEdgeFinset G v
          · simp [matchingConstraintMatrix, matchingConstraintDegreeRow, hinc]
          · simp [matchingConstraintMatrix, matchingConstraintDegreeRow, hinc]
    _ = (incidentEdgeFinset G v).sum (fun e ↦ graphEdgeCoordinateReindex (G := G) y e) := by
          rw [← Finset.sum_filter]
          simp

/-- The odd-set row for `U` evaluates to the corresponding blossom
left-hand side. -/
private theorem matchingConstraintOddRowEval
    (y : Fin (Fintype.card G.edgeSet) → ℝ)
    (U : MatchingConstraintOddSet (V := V)) :
    (matchingConstraintMatrix (G := G) *ᵥ y)
        ((Fintype.equivFin (MatchingConstraintRow (G := G)))
          (matchingConstraintOddRow (G := G) U)) =
      blossomVector G U.1 ⬝ᵥ graphEdgeCoordinateReindex (G := G) y := by
  -- The odd-set row is the indicator of the induced-edge finset `(G.inducedEdgeCoordFinset U)`.
  rw [matchingConstraintRowEvalNative (G := G) y]
  calc
    ∑ e : G.edgeSet,
        matchingConstraintMatrix (G := G)
            ((Fintype.equivFin (MatchingConstraintRow (G := G)))
              (matchingConstraintOddRow (G := G) U))
            ((Fintype.equivFin G.edgeSet) e) *
          graphEdgeCoordinateReindex (G := G) y e =
      ∑ e : G.edgeSet,
        if e ∈ (G.inducedEdgeCoordFinset U.1) then graphEdgeCoordinateReindex (G := G) y e else 0 := by
          refine Finset.sum_congr rfl ?_
          intro e he
          by_cases hU : e ∈ (G.inducedEdgeCoordFinset U.1)
          · simp [matchingConstraintMatrix, matchingConstraintOddRow, hU]
          · simp [matchingConstraintMatrix, matchingConstraintOddRow, hU]
    _ = blossomVector G U.1 ⬝ᵥ graphEdgeCoordinateReindex (G := G) y := by
          rw [blossomVector_dot_eq_inducedEdgeSum (G := G) U.1
            (graphEdgeCoordinateReindex (G := G) y)]
          rw [← Finset.sum_filter]
          simp

/-- The explicit finite matrix presentation encodes exactly the native
matching-constraint system after reindexing coordinates. -/
private theorem graphEdgeCoordinateReindex_mem_matchingConstraintSet_iff
    {y : Fin (Fintype.card G.edgeSet) → ℝ} :
    graphEdgeCoordinateReindex (G := G) y ∈ G.matchingConstraintSet ↔
      y ∈ primal_feasible_region (matchingConstraintMatrix (G := G))
        (matchingConstraintRhs (G := G)) := by
  constructor
  · intro hy
    rcases (SimpleGraph.mem_matchingConstraintSet_iff
      (G := G) (x := graphEdgeCoordinateReindex (G := G) y)).1 hy with
      ⟨hy_nonneg, hy_deg, hy_odd⟩
    rw [mem_primal_feasible_region_iff]
    intro i
    let row : MatchingConstraintRow (G := G) :=
      (Fintype.equivFin (MatchingConstraintRow (G := G))).symm i
    match hrow : row with
    | Sum.inl e =>
        have hi :
            (Fintype.equivFin (MatchingConstraintRow (G := G)))
              (matchingConstraintNonnegRow (G := G) e) = i := by
          simpa [row, matchingConstraintNonnegRow] using!
            congrArg (Fintype.equivFin (MatchingConstraintRow (G := G))) hrow.symm
        have hrowEval :
            (matchingConstraintMatrix (G := G) *ᵥ y) i =
              -graphEdgeCoordinateReindex (G := G) y e := by
          rw [← hi]
          exact matchingConstraintNonnegRowEval (G := G) y e
        have hrhs :
            matchingConstraintRhs (G := G) i = 0 := by
          rw [← hi]
          simp [matchingConstraintRhs, matchingConstraintNonnegRow]
        -- The native nonnegativity constraint is exactly the negated row inequality.
        calc
          (matchingConstraintMatrix (G := G) *ᵥ y) i
              = -graphEdgeCoordinateReindex (G := G) y e := hrowEval
          _ ≤ 0 := by linarith [hy_nonneg e]
          _ = matchingConstraintRhs (G := G) i := hrhs.symm
    | Sum.inr (Sum.inl v) =>
        have hi :
            (Fintype.equivFin (MatchingConstraintRow (G := G)))
              (matchingConstraintDegreeRow (G := G) v) = i := by
          simpa [row, matchingConstraintDegreeRow] using!
            congrArg (Fintype.equivFin (MatchingConstraintRow (G := G))) hrow.symm
        have hrowEval :
            (matchingConstraintMatrix (G := G) *ᵥ y) i =
              (incidentEdgeFinset G v).sum
                (fun e ↦ graphEdgeCoordinateReindex (G := G) y e) := by
          rw [← hi]
          exact matchingConstraintDegreeRowEval (G := G) y v
        have hrhs :
            matchingConstraintRhs (G := G) i = 1 := by
          rw [← hi]
          simp [matchingConstraintRhs, matchingConstraintDegreeRow]
        -- The native degree inequality is exactly the stored degree row.
        calc
          (matchingConstraintMatrix (G := G) *ᵥ y) i
              = (incidentEdgeFinset G v).sum
                  (fun e ↦ graphEdgeCoordinateReindex (G := G) y e) := hrowEval
          _ ≤ 1 := by
            rw [← incidenceFilter_sum_eq_incidentEdgeFinset_sum (G := G)]
            exact hy_deg v
          _ = matchingConstraintRhs (G := G) i := hrhs.symm
    | Sum.inr (Sum.inr U) =>
        have hi :
            (Fintype.equivFin (MatchingConstraintRow (G := G)))
              (matchingConstraintOddRow (G := G) U) = i := by
          simpa [row, matchingConstraintOddRow] using!
            congrArg (Fintype.equivFin (MatchingConstraintRow (G := G))) hrow.symm
        have hrowEval :
            (matchingConstraintMatrix (G := G) *ᵥ y) i =
              blossomVector G U.1 ⬝ᵥ graphEdgeCoordinateReindex (G := G) y := by
          rw [← hi]
          exact matchingConstraintOddRowEval (G := G) y U
        have hrhs :
            matchingConstraintRhs (G := G) i = blossomRhs U.1 := by
          rw [← hi]
          simp [matchingConstraintRhs, matchingConstraintOddRow]
        -- The native odd-set inequality is exactly the stored blossom row.
        calc
          (matchingConstraintMatrix (G := G) *ᵥ y) i
              = blossomVector G U.1 ⬝ᵥ graphEdgeCoordinateReindex (G := G) y := hrowEval
          _ ≤ blossomRhs U.1 := by
            rw [blossomVector_dot_eq_inducedEdgeSum]
            exact hy_odd U.1 U.2
          _ = matchingConstraintRhs (G := G) i := hrhs.symm
  · intro hy
    rw [mem_primal_feasible_region_iff] at hy
    refine (SimpleGraph.mem_matchingConstraintSet_iff
      (G := G) (x := graphEdgeCoordinateReindex (G := G) y)).2 ?_
    refine ⟨?_, ?_, ?_⟩
    · intro e
      have hyRow :=
        hy ((Fintype.equivFin (MatchingConstraintRow (G := G)))
          (matchingConstraintNonnegRow (G := G) e))
      -- Read the stored nonnegativity row back as `0 ≤ x_e`.
      simpa [matchingConstraintNonnegRowEval (G := G) y e, matchingConstraintRhs,
        matchingConstraintNonnegRow] using hyRow
    · intro v
      have hyRow :=
        hy ((Fintype.equivFin (MatchingConstraintRow (G := G)))
          (matchingConstraintDegreeRow (G := G) v))
      -- Read the stored degree row back as the native incident-edge inequality.
      simpa [matchingConstraintDegreeRowEval (G := G) y v, matchingConstraintRhs,
        matchingConstraintDegreeRow, ← incidenceFilter_sum_eq_incidentEdgeFinset_sum] using! hyRow
    · intro U hUodd
      have hyRow :=
        hy ((Fintype.equivFin (MatchingConstraintRow (G := G)))
          (matchingConstraintOddRow (G := G) ⟨U, hUodd⟩))
      -- Read the stored odd-set row back as the native blossom inequality.
      simpa [matchingConstraintOddRowEval (G := G) y ⟨U, hUodd⟩, matchingConstraintRhs,
        matchingConstraintOddRow, blossomVector_dot_eq_inducedEdgeSum, blossomRhs] using! hyRow

/-- After reindexing edge coordinates, `matchingIncidencePolytope G` becomes the
explicit finite polyhedron encoded by `matchingConstraintMatrix G` and `matchingConstraintRhs G`.
-/
private theorem matchingPolytopeReindexed_eq_polyhedron :
    matchingPolytopeReindexed (G := G) =
      primal_feasible_region (matchingConstraintMatrix (G := G))
        (matchingConstraintRhs (G := G)) := by
  ext y
  rw [mem_matchingPolytopeReindexed_iff, matchingPolytope_eq_matchingConstraintSet (G := G)]
  exact graphEdgeCoordinateReindex_mem_matchingConstraintSet_iff (G := G)

/-- The singleton active face of the odd row for `U` is exactly the
reindexed blossom equality face. -/
private theorem oddRowActiveFace_eq_reindexedBlossomFace
    (U : Set V) (hUodd : Odd U.ncard) :
    active_constraint_face (matchingConstraintMatrix (G := G))
        (matchingConstraintRhs (G := G))
        ({(Fintype.equivFin (MatchingConstraintRow (G := G)))
            (matchingConstraintOddRow (G := G) ⟨U, hUodd⟩)} :
          Set (Fin (matchingConstraintRowCount (G := G)))) =
      matchingPolytopeReindexedBlossomFace (G := G) U := by
  ext y
  constructor
  · intro hy
    have hyPoly :
        y ∈ primal_feasible_region (matchingConstraintMatrix (G := G))
          (matchingConstraintRhs (G := G)) :=
      mem_polyhedron_of_mem_active_constraint_face hy
    have hyMatch : y ∈ matchingPolytopeReindexed (G := G) := by
      rw [matchingPolytopeReindexed_eq_polyhedron (G := G)]
      exact hyPoly
    have hyEq :
        blossomVector G U ⬝ᵥ graphEdgeCoordinateReindex (G := G) y = blossomRhs U := by
      have hyRow :
          (matchingConstraintMatrix (G := G) *ᵥ y)
              ((Fintype.equivFin (MatchingConstraintRow (G := G)))
                (matchingConstraintOddRow (G := G) ⟨U, hUodd⟩)) =
            matchingConstraintRhs (G := G)
              ((Fintype.equivFin (MatchingConstraintRow (G := G)))
                (matchingConstraintOddRow (G := G) ⟨U, hUodd⟩)) :=
        (mem_active_constraint_face_iff.mp hy).1 _ (by simp)
      simpa [matchingConstraintOddRowEval (G := G) y ⟨U, hUodd⟩,
        matchingConstraintRhs, matchingConstraintOddRow] using hyRow
    -- The active odd row records the blossom equality after undoing the reindexing.
    rw [mem_matchingPolytopeReindexedBlossomFace_iff]
    exact (mem_blossomFace_iff (G := G) (U := U)
      (x := graphEdgeCoordinateReindex (G := G) y)).2
      ⟨(mem_matchingPolytopeReindexed_iff (G := G)).1 hyMatch, hyEq⟩
  · intro hy
    have hyFaceNative :
        graphEdgeCoordinateReindex (G := G) y ∈ blossomFace G U :=
      (mem_matchingPolytopeReindexedBlossomFace_iff (G := G) (U := U)).1 hy
    have hyPoly :
        y ∈ primal_feasible_region (matchingConstraintMatrix (G := G))
          (matchingConstraintRhs (G := G)) := by
      rw [← matchingPolytopeReindexed_eq_polyhedron (G := G)]
      exact (mem_matchingPolytopeReindexed_iff (G := G)).2
        ((mem_blossomFace_iff (G := G) (U := U)
          (x := graphEdgeCoordinateReindex (G := G) y)).1 hyFaceNative).1
    have hyEq :
        blossomVector G U ⬝ᵥ graphEdgeCoordinateReindex (G := G) y = blossomRhs U :=
      (mem_blossomFace_iff (G := G) (U := U)
        (x := graphEdgeCoordinateReindex (G := G) y)).1 hyFaceNative |>.2
    -- The blossom equality is exactly the equality attached to the odd row for `U`.
    refine (mem_active_constraint_face_iff).2 ?_
    refine ⟨?_, ?_⟩
    · intro i hi
      have hiRow :
          i =
            (Fintype.equivFin (MatchingConstraintRow (G := G)))
              (matchingConstraintOddRow (G := G) ⟨U, hUodd⟩) := by
        simpa using hi
      rw [hiRow]
      simpa [matchingConstraintOddRowEval (G := G) y ⟨U, hUodd⟩, matchingConstraintRhs,
        matchingConstraintOddRow] using hyEq
    · intro i hi
      exact hyPoly i

/-- A nonempty proper vertex subset of the support of an odd cycle spans
at most one fewer cycle edge than vertices. -/
private lemma properCycleSubset_edgeCountBound
    {u : V} {p : G.Walk u u}
    (hpCycle : p.IsCycle)
    {T : Set V}
    (hT_nonempty : T.Nonempty)
    (hT_subset : T ⊆ p.toSubgraph.verts)
    (hT_ne : T ≠ p.toSubgraph.verts) :
    Fintype.card ((p.toSubgraph.induce T).edgeSet) ≤ T.ncard - 1 := by
  classical
  let C : SimpleGraph V := p.toSubgraph.spanningCoe
  obtain ⟨vIn, hvIn⟩ := hT_nonempty
  have hcomp_nonempty : (p.toSubgraph.verts \ T).Nonempty := by
    by_contra hEmpty
    apply hT_ne
    ext v
    constructor
    · exact fun hv ↦ hT_subset hv
    · intro hv
      by_cases hvT : v ∈ T
      · exact hvT
      · exfalso
        exact hEmpty ⟨v, hv, hvT⟩
  obtain ⟨vOut, hvOut, hvOutNot⟩ := hcomp_nonempty
  have hConn : p.toSubgraph.Connected := p.toSubgraph_connected
  obtain ⟨-, hwalk⟩ :=
    (SimpleGraph.Subgraph.connected_iff_forall_exists_walk_subgraph (H := p.toSubgraph)).1 hConn
  obtain ⟨q, hq_le⟩ := hwalk (hT_subset hvIn) hvOut
  let qC : C.Walk vIn vOut := q.transfer C fun e he ↦ by
    rw [SimpleGraph.Subgraph.edgeSet_spanningCoe]
    apply SimpleGraph.Subgraph.edgeSet_mono hq_le
    rwa [q.edgeSet_toSubgraph]
  have hcut_nonempty : (C.cutEdgeFinset T).Nonempty := by
    rcases SimpleGraph.Walk.exists_mem_cutEdgeFinset_of_separated qC hvIn hvOutNot with
      ⟨e, heCut, -⟩
    exact ⟨e, heCut⟩
  have hdeg_sum :
      Finset.sum T.toFinset (fun v ↦ C.degree v) = 2 * T.toFinset.card := by
    calc
      Finset.sum T.toFinset (fun v ↦ C.degree v) =
          Finset.sum T.toFinset (fun _ : V ↦ (2 : ℕ)) := by
            refine Finset.sum_congr rfl ?_
            intro v hv
            have hvVerts : v ∈ p.toSubgraph.verts := hT_subset (by simpa using hv)
            have hvSupport : v ∈ p.support := p.mem_verts_toSubgraph.mp hvVerts
            have hdeg : p.toSubgraph.degree v = 2 := by
              rw [← SimpleGraph.Subgraph.finset_card_neighborSet_eq_degree
                (G' := p.toSubgraph) (v := v)]
              simpa [Set.toFinset_card] using
                hpCycle.ncard_neighborSet_toSubgraph_eq_two hvSupport
            simpa [C] using (SimpleGraph.Subgraph.degree_spanningCoe
              (G' := p.toSubgraph) v).trans hdeg
      _ = T.toFinset.card * 2 := by simp
      _ = 2 * T.toFinset.card := by rw [Nat.mul_comm]
  have hcut_positive : 0 < (C.cutEdgeFinset T).card := by
    exact Finset.card_pos.mpr hcut_nonempty
  have hcount :
      2 * T.toFinset.card =
        2 * ((C.inducedEdgeCoordFinset T)).card + (C.cutEdgeFinset T).card := by
    calc
      2 * T.toFinset.card = Finset.sum T.toFinset (fun v ↦ C.degree v) := by
        symm
        exact hdeg_sum
      _ = 2 * ((C.inducedEdgeCoordFinset T)).card + (C.cutEdgeFinset T).card :=
        SimpleGraph.sum_degrees_eq_two_mul_induced_add_cut (G := C) T
  have hcut_two : 2 ≤ (C.cutEdgeFinset T).card := by
    omega
  have hedge_eq :
      ((C.inducedEdgeCoordFinset T)).card = Fintype.card ((p.toSubgraph.induce T).edgeSet) := by
    have hsumCard :
        ((C.inducedEdgeCoordFinset T)).sum (fun _ ↦ (1 : ℝ)) =
          Fintype.card (((⊤ : C.Subgraph).induce T).edgeSet) := by
      simpa [SimpleGraph.Subgraph.edgeIncidenceVector_apply] using
        SimpleGraph.Subgraph.sum_edgeIncidenceVector_induced (⊤ : C.Subgraph) T.toFinset
    have hedgeSetEq :
        (((⊤ : C.Subgraph).induce T).edgeSet) = (p.toSubgraph.induce T).edgeSet := by
      ext e
      induction e using Sym2.inductionOn with
      | _ v w => rfl
    calc
      ((C.inducedEdgeCoordFinset T)).card = Fintype.card (((⊤ : C.Subgraph).induce T).edgeSet) := by
        simpa using hsumCard
      _ = Fintype.card ((p.toSubgraph.induce T).edgeSet) := by
        rw [hedgeSetEq]
  have hbound_nat :
      Fintype.card ((p.toSubgraph.induce T).edgeSet) ≤ T.toFinset.card - 1 := by
    rw [hedge_eq] at hcount
    omega
  rwa [Set.ncard_eq_toFinset_card']

/-- The half-incidence witness for an odd cycle satisfies every odd-set
row except the blossom row indexed by the full cycle support. -/
private lemma halfOddCycleWitness_satisfiesOtherOddSetRows
    {u : V} {p : G.Walk u u}
    (hpCycle : p.IsCycle) (hpOdd : Odd p.length) :
    let U : Set V := p.toSubgraph.verts
    let x : G.edgeSet → ℝ := fun e ↦ (1 / 2 : ℝ) * p.toSubgraph.edgeIncidenceVector ℝ e
    ∀ S : Set V, Odd S.ncard → S ≠ U →
      ((G.inducedEdgeCoordFinset S)).sum x ≤ blossomRhs S := by
  classical
  let U : Set V := p.toSubgraph.verts
  let x : G.edgeSet → ℝ := fun e ↦ (1 / 2 : ℝ) * p.toSubgraph.edgeIncidenceVector ℝ e
  change ∀ S : Set V, Odd S.ncard → S ≠ U → ((G.inducedEdgeCoordFinset S)).sum x ≤ blossomRhs S
  intro S hSodd hS_ne
  let T : Set V := S ∩ U
  have hsumT :
      ((G.inducedEdgeCoordFinset S)).sum x = (Fintype.card ((p.toSubgraph.induce T).edgeSet) : ℝ) / 2 := by
    have hInduceEq :
        (p.toSubgraph.induce S).edgeSet = (p.toSubgraph.induce T).edgeSet := by
      ext e
      induction e using Sym2.inductionOn with
      | _ v w =>
        simp only [SimpleGraph.Subgraph.mem_edgeSet]
        constructor
        · rintro ⟨hv, hw, h⟩
          exact ⟨⟨hv, p.toSubgraph.edge_vert h⟩, ⟨hw, p.toSubgraph.edge_vert h.symm⟩, h⟩
        · rintro ⟨hv, hw, h⟩
          exact ⟨hv.1, hw.1, h⟩
    calc
      ((G.inducedEdgeCoordFinset S)).sum x =
          (1 / 2 : ℝ) * ((G.inducedEdgeCoordFinset S)).sum (p.toSubgraph.edgeIncidenceVector ℝ) := by
            simp only [x, Finset.mul_sum]
      _ = (1 / 2 : ℝ) * Fintype.card ((p.toSubgraph.induce S).edgeSet) := by
            congr 1
            simpa only [Set.coe_toFinset] using
              SimpleGraph.Subgraph.sum_edgeIncidenceVector_induced p.toSubgraph S.toFinset
      _ = (Fintype.card ((p.toSubgraph.induce T).edgeSet) : ℝ) / 2 := by
            rw [hInduceEq]
            ring
  by_cases hT_empty : T = ∅
  · have hcard_zero :
        Fintype.card ((p.toSubgraph.induce T).edgeSet) = 0 := by
      rw [hT_empty]
      simp
    have hrhs_nonneg : 0 ≤ blossomRhs S := by
      rcases hSodd with ⟨k, hk⟩
      rw [blossomRhs, hk]
      norm_num
    -- When `S ∩ U = ∅`, the witness has zero mass on the odd-set row.
    rw [hsumT, hcard_zero]
    linarith
  · by_cases hT_full : T = U
    · have hUSubset : U ⊆ S := by
        intro v hv
        have : v ∈ T := by simpa [T, hT_full] using hv
        exact this.1
      have hlt : U.ncard < S.ncard := Set.ncard_lt_ncard (lt_of_le_of_ne hUSubset (Ne.symm hS_ne))
      have hsumU :
          Fintype.card ((p.toSubgraph.induce T).edgeSet) = U.ncard := by
        rw [hT_full, show p.toSubgraph.induce U = p.toSubgraph from p.toSubgraph.induce_self_verts]
        exact (Walk.IsCycle.ncard_verts_toSubgraph_eq_card_edgeSet (G := G) (p := p) hpCycle).symm
      rw [hsumT, hsumU, blossomRhs]
      have hnat : U.ncard ≤ S.ncard - 1 := by omega
      have hl : U.ncard + 1 ≤ S.ncard := by omega
      exact (by exact_mod_cast hl : (U.ncard : ℝ) + 1 ≤ S.ncard) |> fun h ↦ by linarith
    · have hT_nonempty : T.Nonempty := by
        refine Set.nonempty_iff_ne_empty.mpr ?_
        exact hT_empty
      have hT_subset : T ⊆ p.toSubgraph.verts := by
        intro v hv
        exact hv.2
      have hproper :
          Fintype.card ((p.toSubgraph.induce T).edgeSet) ≤ T.ncard - 1 :=
        properCycleSubset_edgeCountBound (G := G) (p := p) hpCycle hT_nonempty hT_subset hT_full
      have hT_le_S : T.ncard ≤ S.ncard := Set.ncard_mono (by intro v hv; exact hv.1)
      rw [hsumT, blossomRhs]
      have hnat :
          Fintype.card ((p.toSubgraph.induce T).edgeSet) ≤ S.ncard - 1 := by
        exact le_trans hproper (by omega)
      have hpos := hSodd.pos
      have hl : Fintype.card ((p.toSubgraph.induce T).edgeSet) + 1 ≤ S.ncard := by omega
      have hr : (Fintype.card ((p.toSubgraph.induce T).edgeSet) : ℝ) + 1 ≤ S.ncard := by exact_mod_cast hl
      linarith

/-- The odd-cycle blossom row is irredundant in the finite matching
constraint presentation. -/
private lemma oddCycleBlossomRow_isIrredundant
    {u : V} {p : G.Walk u u}
    (hpCycle : p.IsCycle) (hpOdd : Odd p.length) :
    let U : Set V := p.toSubgraph.verts
    let j :=
      (Fintype.equivFin (MatchingConstraintRow (G := G)))
        (matchingConstraintOddRow (G := G)
          ⟨U, (halfOddCycleIncidence_spec (G := G) (p := p) hpCycle hpOdd).1⟩)
    is_irredundant_row (matchingConstraintMatrix (G := G))
      (matchingConstraintRhs (G := G)) j := by
  classical
  let U : Set V := p.toSubgraph.verts
  let x : G.edgeSet → ℝ := fun e ↦ (1 / 2 : ℝ) * p.toSubgraph.edgeIncidenceVector ℝ e
  let y : Fin (Fintype.card G.edgeSet) → ℝ :=
    (graphEdgeCoordinateReindex (G := G)).symm x
  rcases halfOddCycleIncidence_spec (G := G) (p := p) hpCycle hpOdd with
    ⟨hUodd, hx_deg, hstrict⟩
  let j :=
    (Fintype.equivFin (MatchingConstraintRow (G := G)))
      (matchingConstraintOddRow (G := G) ⟨U, hUodd⟩)
  have hxy : graphEdgeCoordinateReindex (G := G) y = x :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  change is_irredundant_row _ _ j
  refine ⟨y, ?_, ?_⟩
  · intro i hi
    obtain ⟨row, rfl⟩ := (Fintype.equivFin (MatchingConstraintRow (G := G))).surjective i
    rcases row with e | v | W
    · rw [matchingConstraintNonnegRowEval, hxy]
      simpa [matchingConstraintRhs] using neg_nonpos.mpr
        (((mem_matchingDegreeConstraintSet_iff (G := G) (x := x)).1 hx_deg).2 e)
    · rw [matchingConstraintDegreeRowEval, hxy]
      simpa [matchingConstraintRhs] using
        (((mem_matchingDegreeConstraintSet_iff (G := G) (x := x)).1 hx_deg).1 v)
    · have hne : W.1 ≠ U := by
        intro he
        apply hi
        exact congrArg (fun z ↦ (Fintype.equivFin (MatchingConstraintRow (G := G)))
          (matchingConstraintOddRow (G := G) z)) (Subtype.ext he)
      rw [matchingConstraintOddRowEval, hxy, blossomVector_dot_eq_inducedEdgeSum]
      simpa [matchingConstraintRhs, x] using
        halfOddCycleWitness_satisfiesOtherOddSetRows (G := G) hpCycle hpOdd W.1 W.2 hne
  · change matchingConstraintRhs (G := G) j < (matchingConstraintMatrix (G := G) *ᵥ y) j
    dsimp only [j]
    rw [matchingConstraintOddRowEval, hxy]
    simpa [matchingConstraintRhs, matchingConstraintOddRow, U, x] using hstrict

/-- If `G` is not bipartite, then some blossom inequality is facet-defining for
the matching polytope of `G`. -/
theorem exists_blossomFacet_of_not_isBipartite
    (hG : ¬ G.IsBipartite) :
    ∃ U : Set V, Odd U.ncard ∧
      is_valid_inequality G.matchingIncidencePolytope (blossomVector G U) (blossomRhs U) ∧
        IsFacetOf G.matchingIncidencePolytope (blossomFace G U) := by
  classical
  obtain ⟨u, p, hpCycle, hpOdd⟩ :
      ∃ u : V, ∃ p : G.Walk u u, p.IsCycle ∧ Odd p.length := by
    by_contra hNo
    apply hG ((SimpleGraph.isBipartite_iff_no_odd_cycle G).2 ?_)
    intro u p hpCycle hpOdd
    exact hNo ⟨u, p, hpCycle, hpOdd⟩
  let U : Set V := p.toSubgraph.verts
  rcases halfOddCycleIncidence_spec (G := G) (p := p) hpCycle hpOdd with ⟨hUodd, -, -⟩
  refine ⟨U, hUodd, ?_, ?_⟩
  · exact IsMatchingDegreeSystemChvatalInequality.isValid G
      (G.blossom_isMatchingDegreeSystemChvatalInequality U hUodd)
  · let A := matchingConstraintMatrix (G := G)
    let b := matchingConstraintRhs (G := G)
    let j : Fin (matchingConstraintRowCount (G := G)) :=
      (Fintype.equivFin (MatchingConstraintRow (G := G)))
        (matchingConstraintOddRow (G := G) ⟨U, hUodd⟩)
    let Fflat : Set (Fin (Fintype.card G.edgeSet) → ℝ) :=
      active_constraint_face A b ({j} : Set (Fin (matchingConstraintRowCount (G := G))))
    have hrow_irredundant : is_irredundant_row A b j := by
      simpa [A, b, j, U] using
        oddCycleBlossomRow_isIrredundant (G := G) (p := p) hpCycle hpOdd
    have hzero_poly :
        (0 : Fin (Fintype.card G.edgeSet) → ℝ) ∈ primal_feasible_region A b := by
      rw [← matchingPolytopeReindexed_eq_polyhedron (G := G), mem_matchingPolytopeReindexed_iff]
      rw [matchingPolytope_eq_matchingConstraintSet (G := G)]
      refine (SimpleGraph.mem_matchingConstraintSet_iff (G := G) (x := 0)).2 ?_
      refine ⟨?_, ?_, ?_⟩
      · intro e
        simp
      · intro v
        simp
      · intro S hSodd
        rcases hSodd with ⟨k, hk⟩
        simp [hk]
    have hrow_not_implicit : ¬ is_implicit_equality A b j := by
      intro hj_implicit
      have hz_eq : (A *ᵥ (0 : Fin (Fintype.card G.edgeSet) → ℝ)) j = b j :=
        hj_implicit hzero_poly
      have hUthree : 3 ≤ U.ncard := by
        change 3 ≤ p.toSubgraph.verts.ncard
        rw [Walk.IsCycle.ncard_verts_toSubgraph_eq_length (G := G) hpCycle]
        exact hpCycle.three_le_length
      have hblossom_pos : 0 < blossomRhs U := by
        rw [blossomRhs]
        have hreal : (3 : ℝ) ≤ U.ncard := by exact_mod_cast hUthree
        nlinarith
      have hbval : b j = blossomRhs U := by
        simp [A, b, j, matchingConstraintRhs, matchingConstraintOddRow]
      have hzeroEval : (A *ᵥ (0 : Fin (Fintype.card G.edgeSet) → ℝ)) j = 0 := by
        simp [A]
      rw [hzeroEval, hbval] at hz_eq
      linarith
    have hrow_remaining : j ∈ remaining_inequality_indices A b :=
      (mem_remaining_inequality_indices_iff A b j).2 hrow_not_implicit
    have hflat_nonempty : Fflat.Nonempty := by
      obtain ⟨y, hy, -⟩ :=
        exists_mem_singleton_face_strict_on_other_rows
          A b j ⟨0, hzero_poly⟩ hrow_irredundant
      exact ⟨y, hy⟩
    have hflat_codim :
        Module.finrank ℝ (affineSpan ℝ Fflat).direction + 1 =
          Module.finrank ℝ (affineSpan ℝ (primal_feasible_region A b)).direction := by
      exact finrank_direction_affineSpan_add_one_eq_of_irredundant_singleton
        A b j hrow_remaining hrow_irredundant
    have hflat_facet :
        IsFacetOf (primal_feasible_region A b) Fflat := by
      -- The singleton active face is exposed and has codimension one by irredundancy.
      exact (isFacetOf_iff).2
        ⟨hflat_nonempty, active_constraint_face_isExposed A b ({j} : Set _), hflat_codim⟩
    -- Transport the codimension-one singleton face back to the native edge coordinates.
    apply (isFacetOf_image_continuousLinearEquiv (graphEdgeCoordinateReindex (G := G)).symm).2
    change IsFacetOf (matchingPolytopeReindexed (G := G)) (matchingPolytopeReindexedBlossomFace (G := G) U)
    rw [matchingPolytopeReindexed_eq_polyhedron, ← oddRowActiveFace_eq_reindexedBlossomFace (G := G) U hUodd]
    exact hflat_facet

end SimpleGraph
