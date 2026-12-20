/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.LinearOracle
public import ReasLib.Combinatorics.SimpleGraph.Cuts
public import ReasLib.Combinatorics.SimpleGraph.IncidentFinset
public import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The subtour-elimination polytope

The undirected subtour-elimination relaxation consists of nonnegative edge
weights with incident sum two at every vertex and weight at least two across
every nonempty proper cut. The module gives a rational matrix presentation
with bounded coefficient encodings. For rational queries, it formalizes
membership or separation by a violated row and derives linear optimization
through the library's separation-to-optimization theorem.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.5.
-/

public section

namespace SimpleGraph

open scoped BigOperators Matrix Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The undirected subtour-elimination polytope: nonnegative edge weights on `G` satisfying the
degree equations and every nontrivial subtour cut inequality. -/
def subtourEliminationPolytope (G : SimpleGraph V) : Set (G.edgeSet → ℝ) :=
  {x |
    (∀ e, 0 ≤ x e) ∧
      (∀ v : V, (incidentEdgeFinset G v).sum x = 2) ∧
        ∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
          2 ≤ (G.cutEdgeFinset (S : Set V)).sum x}

/-- Membership in `subtourEliminationPolytope G` is exactly the conjunction of nonnegativity,
degree equations, and all proper nonempty subtour cut inequalities. -/
theorem mem_subtourEliminationPolytope_iff
    {G : SimpleGraph V}
    {x : G.edgeSet → ℝ} :
    x ∈ subtourEliminationPolytope G ↔
      (∀ e, 0 ≤ x e) ∧
        (∀ v : V, (incidentEdgeFinset G v).sum x = 2) ∧
          (∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
            2 ≤ (G.cutEdgeFinset (S : Set V)).sum x) := by
  rfl

/-- The canonical `Fin`-indexed view of `subtourEliminationPolytope G`, obtained by reindexing
edge coordinates along `Fintype.equivFin G.edgeSet`. -/
noncomputable def subtourEliminationPolytopeReindexed
    (G : SimpleGraph V) :
    Set (Fin (Fintype.card G.edgeSet) → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet)).symm '' subtourEliminationPolytope G

/-- Membership in the reindexed subtour-elimination polytope means that the corresponding native
edge-coordinate vector lies in `subtourEliminationPolytope G`. -/
theorem mem_subtourEliminationPolytopeReindexed_iff
    {G : SimpleGraph V}
    {y : Fin (Fintype.card G.edgeSet) → ℝ} :
    y ∈ subtourEliminationPolytopeReindexed G ↔
      LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y ∈ subtourEliminationPolytope G := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [LinearEquiv.apply_symm_apply]
    exact hx
  · intro hy
    exact ⟨LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y, hy,
      LinearEquiv.symm_apply_apply _ y⟩

private abbrev ProperSubtourSet (V : Type u) [Fintype V] :=
  {S : Finset V // S.Nonempty ∧ S.card < Fintype.card V}

private abbrev SubtourConstraintRow (G : SimpleGraph V) :=
  G.edgeSet ⊕ (V ⊕ (V ⊕ ProperSubtourSet V))

private noncomputable abbrev subtourConstraintRows (G : SimpleGraph V) : ℕ :=
  Fintype.card (SubtourConstraintRow G)

private noncomputable def subtourConstraintMatrix
    (G : SimpleGraph V) :
    Matrix (Fin (subtourConstraintRows G)) (Fin (Fintype.card G.edgeSet)) ℚ :=
  fun i j ↦
    let row := (Fintype.equivFin (SubtourConstraintRow G)).symm i
    let e := (Fintype.equivFin G.edgeSet).symm j
    match row with
    | Sum.inl e₀ => if e = e₀ then -1 else 0
    | Sum.inr (Sum.inl v) => if (e : Sym2 V) ∈ G.incidenceSet v then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl v)) => if (e : Sym2 V) ∈ G.incidenceSet v then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr S)) =>
        if e ∈ G.cutEdgeFinset (S.1 : Set V) then -1 else 0

private noncomputable def subtourConstraintRhs
    (G : SimpleGraph V) :
    Fin (subtourConstraintRows G) → ℚ :=
  fun i ↦
    match (Fintype.equivFin (SubtourConstraintRow G)).symm i with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 2
    | Sum.inr (Sum.inr (Sum.inl _)) => -2
    | Sum.inr (Sum.inr (Sum.inr _)) => -2

/-- The row encoding of the coordinatewise nonnegativity inequality
`-x_e ≤ 0`. -/
private abbrev subtourConstraintNonnegRow
    (G : SimpleGraph V)
    (e : G.edgeSet) : SubtourConstraintRow G :=
  Sum.inl e

/-- The row encoding of the degree upper bound
`∑_{e incident to v} x_e ≤ 2`. -/
private abbrev subtourConstraintDegreeUpperRow
    (G : SimpleGraph V)
    (v : V) : SubtourConstraintRow G :=
  Sum.inr (Sum.inl v)

/-- The row encoding of the degree lower bound
`-∑_{e incident to v} x_e ≤ -2`. -/
private abbrev subtourConstraintDegreeLowerRow
    (G : SimpleGraph V)
    (v : V) : SubtourConstraintRow G :=
  Sum.inr (Sum.inr (Sum.inl v))

/-- The row encoding of the subtour-cut inequality
`-(G.cutEdgeFinset S).sum x ≤ -2`. -/
private abbrev subtourConstraintCutRow
    (G : SimpleGraph V)
    (S : ProperSubtourSet V) : SubtourConstraintRow G :=
  Sum.inr (Sum.inr (Sum.inr S))

/-- Evaluating a reindexed matrix row is the corresponding native
edge-coordinate sum. -/
private theorem subtourConstraintRowEvalNative
    (G : SimpleGraph V)
    (y : Fin (Fintype.card G.edgeSet) → ℝ)
    (row : SubtourConstraintRow G) :
    (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y)
        ((Fintype.equivFin (SubtourConstraintRow G)) row) =
      ∑ e : G.edgeSet,
        (((subtourConstraintMatrix G)
            ((Fintype.equivFin (SubtourConstraintRow G)) row)
            ((Fintype.equivFin G.edgeSet) e) : ℚ) : ℝ) *
          LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e := by
  -- Reindex the ambient `Fin`-sum back to the native edge owner `G.edgeSet`.
  rw [Matrix.mulVec, dotProduct]
  symm
  exact Fintype.sum_equiv (Fintype.equivFin G.edgeSet) _ _ fun e ↦ by
    simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

/-- The nonnegativity row for `e` evaluates to `-x_e`. -/
private theorem subtourConstraintNonnegRowEval
    (G : SimpleGraph V)
    (y : Fin (Fintype.card G.edgeSet) → ℝ)
    (e : G.edgeSet) :
    (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y)
        ((Fintype.equivFin (SubtourConstraintRow G))
          (subtourConstraintNonnegRow G e)) =
      -(LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) := by
  -- Only the chosen edge contributes, with coefficient `-1`.
  rw [subtourConstraintRowEvalNative]
  calc
    ∑ e' : G.edgeSet,
        (((subtourConstraintMatrix G)
            ((Fintype.equivFin (SubtourConstraintRow G))
              (subtourConstraintNonnegRow G e))
            ((Fintype.equivFin G.edgeSet) e') : ℚ) : ℝ) *
          LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e' =
      ∑ e' : G.edgeSet,
        if e' = e then -(LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e') else 0 := by
          refine Finset.sum_congr rfl ?_
          intro e' he'
          by_cases hee : e' = e
          · simp [subtourConstraintMatrix, subtourConstraintNonnegRow, hee]
          · simp [subtourConstraintMatrix, subtourConstraintNonnegRow, hee]
    _ = -(LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) := by
          rw [Fintype.sum_eq_single e]
          · simp
          · intro e' he'
            simp [he']

/-- The positive degree row at `v` evaluates to the incident-edge sum. -/
private theorem subtourConstraintDegreeUpperRowEval
    (G : SimpleGraph V)
    (y : Fin (Fintype.card G.edgeSet) → ℝ)
    (v : V) :
    (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y)
        ((Fintype.equivFin (SubtourConstraintRow G))
          (subtourConstraintDegreeUpperRow G v)) =
      (incidentEdgeFinset G v).sum (fun e ↦ LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) := by
  -- The positive degree row is the indicator of the incident-edge finset.
  rw [subtourConstraintRowEvalNative]
  calc
    ∑ e : G.edgeSet,
        (((subtourConstraintMatrix G)
            ((Fintype.equivFin (SubtourConstraintRow G))
              (subtourConstraintDegreeUpperRow G v))
            ((Fintype.equivFin G.edgeSet) e) : ℚ) : ℝ) *
          LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e =
      ∑ e : G.edgeSet,
        if e ∈ incidentEdgeFinset G v then LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e else 0 := by
          refine Finset.sum_congr rfl ?_
          intro e he
          by_cases hinc : (e : Sym2 V) ∈ G.incidenceSet v
          · have hmem : e ∈ incidentEdgeFinset G v := by
              simpa [SimpleGraph.edge_mem_incidenceSet_iff, mem_incidentEdgeFinset_iff] using hinc
            simp [subtourConstraintMatrix, subtourConstraintDegreeUpperRow, hinc, hmem]
          · have hmem : e ∉ incidentEdgeFinset G v := by
              simpa [SimpleGraph.edge_mem_incidenceSet_iff, mem_incidentEdgeFinset_iff] using hinc
            simp [subtourConstraintMatrix, subtourConstraintDegreeUpperRow, hinc, hmem]
    _ = (incidentEdgeFinset G v).sum (fun e ↦ LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) := by
          rw [← Finset.sum_filter]
          simp

/-- The negative degree row at `v` evaluates to the negative
incident-edge sum. -/
private theorem subtourConstraintDegreeLowerRowEval
    (G : SimpleGraph V)
    (y : Fin (Fintype.card G.edgeSet) → ℝ)
    (v : V) :
    (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y)
        ((Fintype.equivFin (SubtourConstraintRow G))
          (subtourConstraintDegreeLowerRow G v)) =
      -(incidentEdgeFinset G v).sum (fun e ↦ LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) := by
  -- The negative degree row is the same indicator with coefficient `-1`.
  rw [subtourConstraintRowEvalNative]
  calc
    ∑ e : G.edgeSet,
        (((subtourConstraintMatrix G)
            ((Fintype.equivFin (SubtourConstraintRow G))
              (subtourConstraintDegreeLowerRow G v))
            ((Fintype.equivFin G.edgeSet) e) : ℚ) : ℝ) *
          LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e =
      ∑ e : G.edgeSet,
        if e ∈ incidentEdgeFinset G v then -(LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro e he
          by_cases hinc : (e : Sym2 V) ∈ G.incidenceSet v
          · have hmem : e ∈ incidentEdgeFinset G v := by
              simpa [SimpleGraph.edge_mem_incidenceSet_iff, mem_incidentEdgeFinset_iff] using hinc
            simp [subtourConstraintMatrix, subtourConstraintDegreeLowerRow, hinc, hmem]
          · have hmem : e ∉ incidentEdgeFinset G v := by
              simpa [SimpleGraph.edge_mem_incidenceSet_iff, mem_incidentEdgeFinset_iff] using hinc
            simp [subtourConstraintMatrix, subtourConstraintDegreeLowerRow, hinc, hmem]
    _ = -(incidentEdgeFinset G v).sum (fun e ↦ LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) := by
          rw [← Finset.sum_filter]
          simp [Finset.sum_neg_distrib]

/-- The cut row for `S` evaluates to the negative cut-edge sum. -/
private theorem subtourConstraintCutRowEval
    (G : SimpleGraph V)
    (y : Fin (Fintype.card G.edgeSet) → ℝ)
    (S : ProperSubtourSet V) :
    (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y)
        ((Fintype.equivFin (SubtourConstraintRow G))
          (subtourConstraintCutRow G S)) =
      -(G.cutEdgeFinset (S.1 : Set V)).sum (fun e ↦ LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) := by
  -- The cut row is the indicator of the cut, again with coefficient `-1`.
  rw [subtourConstraintRowEvalNative]
  calc
    ∑ e : G.edgeSet,
        (((subtourConstraintMatrix G)
            ((Fintype.equivFin (SubtourConstraintRow G))
              (subtourConstraintCutRow G S))
            ((Fintype.equivFin G.edgeSet) e) : ℚ) : ℝ) *
          LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e =
      ∑ e : G.edgeSet,
        if e ∈ G.cutEdgeFinset (S.1 : Set V) then -(LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro e he
          by_cases hcut : e ∈ G.cutEdgeFinset (S.1 : Set V)
          · simp [subtourConstraintMatrix, subtourConstraintCutRow, hcut]
          · simp [subtourConstraintMatrix, subtourConstraintCutRow, hcut]
    _ = -(G.cutEdgeFinset (S.1 : Set V)).sum (fun e ↦ LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) := by
          rw [← Finset.sum_filter]
          simp [Finset.sum_neg_distrib]

/-- The explicit rational matrix presentation encodes exactly the native
subtour inequalities after reindexing coordinates. -/
private theorem mem_subtourConstraintPresentation_iff
    (G : SimpleGraph V)
    {y : Fin (Fintype.card G.edgeSet) → ℝ} :
    LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y ∈ subtourEliminationPolytope G ↔
      y ∈ rational_matrix_polyhedron (subtourConstraintMatrix G) (subtourConstraintRhs G) := by
  constructor
  · intro hy
    rcases (mem_subtourEliminationPolytope_iff).1 hy with ⟨hy_nonneg, hy_degree, hy_cut⟩
    rw [mem_rational_matrix_polyhedron]
    intro i
    let row : SubtourConstraintRow G := (Fintype.equivFin (SubtourConstraintRow G)).symm i
    match hrow : row with
    | Sum.inl e =>
        have hrow' :
            (Fintype.equivFin (SubtourConstraintRow G)).symm i =
              subtourConstraintNonnegRow G e := by
          simpa [row, subtourConstraintNonnegRow] using hrow
        have hi :
            (Fintype.equivFin (SubtourConstraintRow G))
                (subtourConstraintNonnegRow G e) = i := by
          exact
            (congrArg (Fintype.equivFin (SubtourConstraintRow G)) hrow').symm.trans
              (Equiv.apply_symm_apply (Fintype.equivFin (SubtourConstraintRow G)) i)
        have hrowEval :
            (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y) i =
              -(LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) := by
          rw [← hi]
          exact subtourConstraintNonnegRowEval G y e
        have hrhs :
            ((subtourConstraintRhs G i : ℚ) : ℝ) = 0 := by
          rw [← hi]
          simp [subtourConstraintRhs, subtourConstraintNonnegRow]
        -- The nonnegativity hypothesis is exactly the negated row inequality.
        calc
          (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y) i
              = -(LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) := hrowEval
          _ ≤ 0 := by linarith [hy_nonneg e]
          _ = ((subtourConstraintRhs G i : ℚ) : ℝ) := hrhs.symm
          _ = (fun i ↦ ((subtourConstraintRhs G i : ℚ) : ℝ)) i := rfl
          _ ≤ (fun i ↦ ((subtourConstraintRhs G i : ℚ) : ℝ)) i := le_rfl
    | Sum.inr (Sum.inl v) =>
        have hrow' :
            (Fintype.equivFin (SubtourConstraintRow G)).symm i =
              subtourConstraintDegreeUpperRow G v := by
          simpa [row, subtourConstraintDegreeUpperRow] using hrow
        have hi :
            (Fintype.equivFin (SubtourConstraintRow G))
                (subtourConstraintDegreeUpperRow G v) = i := by
          exact
            (congrArg (Fintype.equivFin (SubtourConstraintRow G)) hrow').symm.trans
              (Equiv.apply_symm_apply (Fintype.equivFin (SubtourConstraintRow G)) i)
        have hrowEval :
            (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y) i =
              (incidentEdgeFinset G v).sum (fun e ↦ LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) := by
          rw [← hi]
          exact subtourConstraintDegreeUpperRowEval G y v
        have hrhs :
            ((subtourConstraintRhs G i : ℚ) : ℝ) = 2 := by
          rw [← hi]
          simp [subtourConstraintRhs, subtourConstraintDegreeUpperRow]
        -- The stored upper-degree row is one half of the degree equation.
        calc
          (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y) i
              = (incidentEdgeFinset G v).sum (fun e ↦ LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) := hrowEval
          _ = 2 := hy_degree v
          _ = ((subtourConstraintRhs G i : ℚ) : ℝ) := hrhs.symm
          _ = (fun i ↦ ((subtourConstraintRhs G i : ℚ) : ℝ)) i := rfl
          _ ≤ (fun i ↦ ((subtourConstraintRhs G i : ℚ) : ℝ)) i := le_rfl
    | Sum.inr (Sum.inr (Sum.inl v)) =>
        have hrow' :
            (Fintype.equivFin (SubtourConstraintRow G)).symm i =
              subtourConstraintDegreeLowerRow G v := by
          simpa [row, subtourConstraintDegreeLowerRow] using hrow
        have hi :
            (Fintype.equivFin (SubtourConstraintRow G))
                (subtourConstraintDegreeLowerRow G v) = i := by
          exact
            (congrArg (Fintype.equivFin (SubtourConstraintRow G)) hrow').symm.trans
              (Equiv.apply_symm_apply (Fintype.equivFin (SubtourConstraintRow G)) i)
        have hrowEval :
            (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y) i =
              -(incidentEdgeFinset G v).sum (fun e ↦ LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) := by
          rw [← hi]
          exact subtourConstraintDegreeLowerRowEval G y v
        have hrhs :
            ((subtourConstraintRhs G i : ℚ) : ℝ) = -2 := by
          rw [← hi]
          norm_num [subtourConstraintRhs, subtourConstraintDegreeLowerRow]
        -- The stored lower-degree row is the other half of the same degree equation.
        calc
          (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y) i
              = -(incidentEdgeFinset G v).sum (fun e ↦ LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) := hrowEval
          _ = -2 := by rw [hy_degree v]
          _ = ((subtourConstraintRhs G i : ℚ) : ℝ) := hrhs.symm
          _ = (fun i ↦ ((subtourConstraintRhs G i : ℚ) : ℝ)) i := rfl
          _ ≤ (fun i ↦ ((subtourConstraintRhs G i : ℚ) : ℝ)) i := le_rfl
    | Sum.inr (Sum.inr (Sum.inr S)) =>
        have hrow' :
            (Fintype.equivFin (SubtourConstraintRow G)).symm i =
              subtourConstraintCutRow G S := by
          simpa [row, subtourConstraintCutRow] using hrow
        have hi :
            (Fintype.equivFin (SubtourConstraintRow G))
                (subtourConstraintCutRow G S) = i := by
          exact
            (congrArg (Fintype.equivFin (SubtourConstraintRow G)) hrow').symm.trans
              (Equiv.apply_symm_apply (Fintype.equivFin (SubtourConstraintRow G)) i)
        have hrowEval :
            (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y) i =
              -(G.cutEdgeFinset (S.1 : Set V)).sum (fun e ↦ LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) := by
          rw [← hi]
          exact subtourConstraintCutRowEval G y S
        have hrhs :
            ((subtourConstraintRhs G i : ℚ) : ℝ) = -2 := by
          rw [← hi]
          norm_num [subtourConstraintRhs, subtourConstraintCutRow]
        -- The cut rows are exactly the subtour inequalities.
        calc
          (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ y) i
              = -(G.cutEdgeFinset (S.1 : Set V)).sum (fun e ↦ LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) y e) := hrowEval
          _ ≤ -2 := by linarith [hy_cut S.1 S.2.1 S.2.2]
          _ = ((subtourConstraintRhs G i : ℚ) : ℝ) := hrhs.symm
          _ = (fun i ↦ ((subtourConstraintRhs G i : ℚ) : ℝ)) i := rfl
          _ ≤ (fun i ↦ ((subtourConstraintRhs G i : ℚ) : ℝ)) i := le_rfl
  · intro hy
    rw [mem_rational_matrix_polyhedron] at hy
    refine (mem_subtourEliminationPolytope_iff).2 ?_
    constructor
    · intro e
      have hineq :=
        hy ((Fintype.equivFin (SubtourConstraintRow G))
          (subtourConstraintNonnegRow G e))
      have hrow := subtourConstraintNonnegRowEval G y e
      have hrhs :
          ((subtourConstraintRhs G
              ((Fintype.equivFin (SubtourConstraintRow G))
                (subtourConstraintNonnegRow G e)) : ℚ) : ℝ) = 0 := by
        simp [subtourConstraintRhs, subtourConstraintNonnegRow]
      -- A violated nonnegativity row would force a negative coordinate.
      linarith
    constructor
    · intro v
      have hupper :=
        hy ((Fintype.equivFin (SubtourConstraintRow G))
          (subtourConstraintDegreeUpperRow G v))
      have hlower :=
        hy ((Fintype.equivFin (SubtourConstraintRow G))
          (subtourConstraintDegreeLowerRow G v))
      have hupperEval := subtourConstraintDegreeUpperRowEval G y v
      have hlowerEval := subtourConstraintDegreeLowerRowEval G y v
      have hupperRhs :
          ((subtourConstraintRhs G
              ((Fintype.equivFin (SubtourConstraintRow G))
                (subtourConstraintDegreeUpperRow G v)) : ℚ) : ℝ) = 2 := by
        simp [subtourConstraintRhs, subtourConstraintDegreeUpperRow]
      have hlowerRhs :
          ((subtourConstraintRhs G
              ((Fintype.equivFin (SubtourConstraintRow G))
                (subtourConstraintDegreeLowerRow G v)) : ℚ) : ℝ) = -2 := by
        norm_num [subtourConstraintRhs, subtourConstraintDegreeLowerRow]
      -- Combining the upper and lower rows recovers the degree equality.
      linarith
    · intro S hS hcard
      let row : ProperSubtourSet V := ⟨S, hS, hcard⟩
      have hineq :=
        hy ((Fintype.equivFin (SubtourConstraintRow G))
          (subtourConstraintCutRow G row))
      have hrow := subtourConstraintCutRowEval G y row
      have hrhs :
          ((subtourConstraintRhs G
              ((Fintype.equivFin (SubtourConstraintRow G))
                (subtourConstraintCutRow G row)) : ℚ) : ℝ) = -2 := by
        norm_num [subtourConstraintRhs, subtourConstraintCutRow]
      -- The cut row for the packaged proper subset is the desired subtour inequality.
      linarith

/-- Every defining matrix coefficient has constant-size rational
encoding. -/
private theorem subtourConstraintMatrixEntryEncodingBound
    (G : SimpleGraph V) :
    ∀ i : Fin (subtourConstraintRows G), ∀ j : Fin (Fintype.card G.edgeSet),
      EncodingSize.rational (subtourConstraintMatrix G i j) ≤
        (Polynomial.C 8).eval (Fintype.card G.edgeSet) := by
  intro i j
  let row : SubtourConstraintRow G := (Fintype.equivFin (SubtourConstraintRow G)).symm i
  let e : G.edgeSet := (Fintype.equivFin G.edgeSet).symm j
  -- Every coefficient is one of `-1`, `0`, or `1`.
  match hrow : row with
  | Sum.inl e₀ =>
      by_cases he : e = e₀
      · norm_num [subtourConstraintMatrix, row, e, hrow, he, EncodingSize.rational]
      · norm_num [subtourConstraintMatrix, row, e, hrow, he, EncodingSize.rational]
  | Sum.inr (Sum.inl v) =>
      by_cases hinc : (e : Sym2 V) ∈ G.incidenceSet v
      · norm_num [subtourConstraintMatrix, row, e, hrow, hinc, EncodingSize.rational]
      · norm_num [subtourConstraintMatrix, row, e, hrow, hinc, EncodingSize.rational]
  | Sum.inr (Sum.inr (Sum.inl v)) =>
      by_cases hinc : (e : Sym2 V) ∈ G.incidenceSet v
      · norm_num [subtourConstraintMatrix, row, e, hrow, hinc, EncodingSize.rational]
      · norm_num [subtourConstraintMatrix, row, e, hrow, hinc, EncodingSize.rational]
  | Sum.inr (Sum.inr (Sum.inr S)) =>
      by_cases hcut : e ∈ G.cutEdgeFinset (S.1 : Set V)
      · norm_num [subtourConstraintMatrix, row, e, hrow, hcut, EncodingSize.rational]
      · norm_num [subtourConstraintMatrix, row, e, hrow, hcut, EncodingSize.rational]

omit [DecidableEq V] in
/-- Every right-hand-side entry has constant-size rational encoding. -/
private theorem subtourConstraintRhsEncodingBound
    (G : SimpleGraph V) :
    ∀ i : Fin (subtourConstraintRows G),
      EncodingSize.rational (subtourConstraintRhs G i) ≤
        (Polynomial.C 8).eval (Fintype.card G.edgeSet) := by
  intro i
  let row : SubtourConstraintRow G := (Fintype.equivFin (SubtourConstraintRow G)).symm i
  -- Every right-hand side is one of `0`, `2`, or `-2`.
  match hrow : row with
  | Sum.inl e =>
      norm_num [subtourConstraintRhs, row, hrow, EncodingSize.rational]
  | Sum.inr (Sum.inl v) =>
      norm_num [subtourConstraintRhs, row, hrow, EncodingSize.rational]
      decide
  | Sum.inr (Sum.inr (Sum.inl v)) =>
      norm_num [subtourConstraintRhs, row, hrow, EncodingSize.rational]
      decide
  | Sum.inr (Sum.inr (Sum.inr S)) =>
      norm_num [subtourConstraintRhs, row, hrow, EncodingSize.rational]
      decide

/-- The reindexed subtour-elimination relaxation has an exact rational matrix presentation
whose entries and right-hand sides have encoding size at most eight. -/
noncomputable def subtourEliminationWellDescribed
    (G : SimpleGraph V) :
    WellDescribedPolyhedron
      (subtourEliminationPolytopeReindexed G)
      (Fintype.card G.edgeSet) := by
  refine
    { dimension_le_input_length := le_rfl
      rows := subtourConstraintRows G
      matrix := subtourConstraintMatrix G
      rhs := subtourConstraintRhs G
      eq_polyhedron := ?_
      encoding_bound_polynomial := Polynomial.C 8
      matrix_entry_encoding_bound := ?_
      rhs_entry_encoding_bound := ?_ }
  · -- The reindexed relaxation is exactly the explicit rational matrix presentation.
    ext y
    rw [mem_subtourEliminationPolytopeReindexed_iff]
    exact mem_subtourConstraintPresentation_iff G
  · -- The stored matrix coefficients are uniformly bounded by the constant polynomial `8`.
    exact subtourConstraintMatrixEntryEncodingBound G
  · -- The same constant polynomial bounds every right-hand-side entry.
    exact subtourConstraintRhsEncodingBound G

/-- For each rational query, the reindexed subtour-elimination relaxation has a membership
or separating-inequality answer. The solver carries a polynomial bound on recorded runtime. -/
theorem subtourElimination_hasPolynomialTimeSeparation
    (G : SimpleGraph V) :
    HasPolynomialTimeSeparationProblem (subtourEliminationPolytopeReindexed G) := by
  let presentation := subtourEliminationWellDescribed G
  refine ⟨PolynomialTimeQuerySolver.zeroRuntime EncodingSize.rationalVector ?_⟩
  intro y
  let yR : Fin (Fintype.card G.edgeSet) → ℝ := fun j ↦ (y j : ℝ)
  by_cases hy : yR ∈ subtourEliminationPolytopeReindexed G
  · exact LinearSeparationAnswer.inside hy
  · let x := LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin G.edgeSet) yR
    have hx : x ∉ subtourEliminationPolytope G :=
      fun hx ↦ hy (mem_subtourEliminationPolytopeReindexed_iff.mpr hx)
    let answerOfRow (row : SubtourConstraintRow G)
        (hviol : let i := Fintype.equivFin (SubtourConstraintRow G) row
          (subtourConstraintRhs G i : ℝ) <
            (((subtourConstraintMatrix G).map (Rat.castHom ℝ)) *ᵥ yR) i) :
        LinearSeparationAnswer (subtourEliminationPolytopeReindexed G) y :=
      let i : Fin presentation.rows := Fintype.equivFin (SubtourConstraintRow G) row
      have hi : (presentation.rhs i : ℝ) <
          ∑ j, (presentation.matrix i j : ℝ) * (y j : ℝ) := by
        simpa [presentation, subtourEliminationWellDescribed, i, Matrix.mulVec, dotProduct, yR]
          using hviol
      LinearSeparationAnswer.separated
        (LinearSeparationCertificate.ofViolatedRow presentation y i hi)
    by_cases hnonneg : ∀ e, 0 ≤ x e
    · by_cases hdegree : ∀ v, (incidentEdgeFinset G v).sum x = 2
      · let cutWeight (T : ProperSubtourSet V) := (G.cutEdgeFinset (T.1 : Set V)).sum x
        have hviolCut : ∃ S : ProperSubtourSet V, cutWeight S < 2 := by
          have hcut : ¬ ∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
              2 ≤ (G.cutEdgeFinset (S : Set V)).sum x :=
            fun h ↦ hx (mem_subtourEliminationPolytope_iff.mpr ⟨hnonneg, hdegree, h⟩)
          obtain ⟨S, hS⟩ := not_forall.mp hcut
          obtain ⟨hne, hS⟩ := Classical.not_imp.mp hS
          obtain ⟨hcard, hS⟩ := Classical.not_imp.mp hS
          exact ⟨⟨S, hne, hcard⟩, lt_of_not_ge hS⟩
        let candidates : Finset (ProperSubtourSet V) := Finset.univ
        have hnonempty : candidates.Nonempty := by
          obtain ⟨S, _⟩ := hviolCut
          exact ⟨S, Finset.mem_univ _⟩
        let minCut := Classical.indefiniteDescription _
          (Finset.exists_min_image candidates cutWeight hnonempty)
        have hmin : cutWeight minCut.val < 2 := by
          obtain ⟨S, hS⟩ := hviolCut
          exact lt_of_le_of_lt (minCut.property.2 S (Finset.mem_univ _)) hS
        refine answerOfRow (subtourConstraintCutRow G minCut.val) ?_
        dsimp only
        rw [subtourConstraintCutRowEval]
        have hrhs :
            (subtourConstraintRhs G (Fintype.equivFin (SubtourConstraintRow G)
              (subtourConstraintCutRow G minCut.val)) : ℝ) = -2 := by
          norm_num [subtourConstraintRhs, subtourConstraintCutRow]
        rw [hrhs]
        exact neg_lt_neg hmin
      · let entry := Classical.indefiniteDescription _ (not_forall.mp hdegree)
        by_cases hlo : (incidentEdgeFinset G entry.val).sum x < 2
        · refine answerOfRow (subtourConstraintDegreeLowerRow G entry.val) ?_
          dsimp only
          rw [subtourConstraintDegreeLowerRowEval]
          have hrhs :
              (subtourConstraintRhs G (Fintype.equivFin (SubtourConstraintRow G)
                (subtourConstraintDegreeLowerRow G entry.val)) : ℝ) = -2 := by
            norm_num [subtourConstraintRhs, subtourConstraintDegreeLowerRow]
          rw [hrhs]
          exact neg_lt_neg hlo
        · have hhi : 2 < (incidentEdgeFinset G entry.val).sum x :=
            lt_of_le_of_ne (le_of_not_gt hlo) (Ne.symm entry.property)
          refine answerOfRow (subtourConstraintDegreeUpperRow G entry.val) ?_
          dsimp only
          rw [subtourConstraintDegreeUpperRowEval]
          have hrhs : ((subtourConstraintRhs G (Fintype.equivFin (SubtourConstraintRow G)
                (subtourConstraintDegreeUpperRow G entry.val))) : ℝ) = 2 := by
            norm_num [subtourConstraintRhs, subtourConstraintDegreeUpperRow]
          rw [hrhs]
          exact hhi
    · let entry := Classical.indefiniteDescription _ (not_forall.mp hnonneg)
      refine answerOfRow (subtourConstraintNonnegRow G entry.val) ?_
      dsimp only
      rw [subtourConstraintNonnegRowEval]
      simpa [subtourConstraintRhs, subtourConstraintNonnegRow, x]
        using (lt_of_not_ge entry.property)

/-- The rational presentation and separation solver for the reindexed subtour-elimination
relaxation yield a solver for rational linear objectives with polynomially bounded recorded
runtime. Its answers certify infeasibility, unboundedness, or an exact rational optimum. -/
theorem subtourElimination_hasPolynomialTimeOptimization
    (G : SimpleGraph V) :
    HasPolynomialTimeOptimizationProblem (subtourEliminationPolytopeReindexed G) := by
  exact polynomial_time_optimization_of_polynomial_time_separation
    (subtourEliminationWellDescribed G)
    (subtourElimination_hasPolynomialTimeSeparation G)

end

end SimpleGraph
