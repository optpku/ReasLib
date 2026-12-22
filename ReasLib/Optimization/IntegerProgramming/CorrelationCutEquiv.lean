/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.CorrelationPolytope
public import ReasLib.Optimization.IntegerProgramming.CutPolytope
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear equivalence of correlation and cut polytopes

A symmetric `n × n` matrix determines edge coordinates on the complete graph with
`n + 1` vertices. Edges to the extra vertex record the diagonal. Each other edge
records the sum of its endpoint diagonal entries minus twice the corresponding
off-diagonal entry. The resulting linear equivalence maps binary rank-one matrices
to cut-incidence vectors and carries their convex hull to the cut polytope.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.10.2.
-/

@[expose] public section

open Matrix
open scoped ReasLib.Optimization.IntegerProgramming.CorrelationPolytope

namespace ReasLib.Optimization.IntegerProgramming.CorrelationCut

/-- The forward coordinates on ordered pairs read the diagonal at an edge to the last
vertex, use the two diagonal entries minus twice the paired entry on internal pairs,
and vanish when both endpoints are last. -/
def forwardCoord {n : ℕ} (x : RealSymmetricMatrixSpace.Space n) (u v : Fin (n + 1)) : ℝ :=
  if hu : u = Fin.last n then
    if hv : v = Fin.last n then
      0
    else
      x (v.castPred hv) (v.castPred hv)
  else if hv : v = Fin.last n then
    x (u.castPred hu) (u.castPred hu)
  else
    x (u.castPred hu) (u.castPred hu) + x (v.castPred hv) (v.castPred hv) -
      2 * x (u.castPred hu) (v.castPred hv)

/-- The forward coordinate formula is symmetric in the two endpoints. -/
theorem forwardCoord_symm {n : ℕ} (x : RealSymmetricMatrixSpace.Space n) :
    ∀ u v : Fin (n + 1),
      forwardCoord x u v = forwardCoord x v u := by
  intro u v
  by_cases hu : u = Fin.last n
  · by_cases hv : v = Fin.last n
    · -- When both endpoints are the last vertex, both sides are the diagonal fallback value.
      simp [forwardCoord, hu, hv]
    · -- If only `u` is the last vertex, both orientations read the diagonal entry of `v`.
      simp [forwardCoord, hu, hv]
  · by_cases hv : v = Fin.last n
    · -- If only `v` is the last vertex, symmetry is again immediate from the branch choice.
      simp [forwardCoord, hu, hv]
    · -- For two internal vertices, symmetry comes from symmetry of the underlying matrix.
      have hxSymm := x.isSymm
      have hsym :
          x (u.castPred hu) (v.castPred hv) = x (v.castPred hv) (u.castPred hu) := by
        have hentry :=
          congrFun (congrFun hxSymm (u.castPred hu)) (v.castPred hv)
        simpa using hentry.symm
      simp [forwardCoord, hu, hv, hsym, add_comm]

/-- The forward map from correlation coordinates to cut coordinates. -/
def forward (n : ℕ) (x : RealSymmetricMatrixSpace.Space n) :
    complete_graph_edges (n + 1) → ℝ :=
  fun e ↦ Sym2.lift ⟨forwardCoord x, forwardCoord_symm x⟩ e.1

/-- The forward map sends the edge from `i` to the last vertex to the
diagonal entry `xᵢᵢ`. -/
theorem forward_toLast (n : ℕ) (x : RealSymmetricMatrixSpace.Space n) (i : Fin n) :
    forward n x (CompleteGraphEdge.toLast n i) = x i i := by
  -- Evaluating on the edge `(i.castSucc, last)` lands in the branch recording the diagonal entry.
  simp [forward, forwardCoord, CompleteGraphEdge.toLast]

/-- The forward map sends the internal edge `{i,j}` to
`xᵢᵢ + xⱼⱼ - 2 xᵢⱼ`. -/
theorem forward_castSuccPair {n : ℕ} (x : RealSymmetricMatrixSpace.Space n)
    (i j : Fin n) (hij : i ≠ j) :
    forward n x (CompleteGraphEdge.castSuccPair i j hij) = x i i + x j j - 2 * x i j := by
  -- On internal edges, both endpoints lie in the first `n` vertices, so the affine expression is
  -- the final branch of the coordinate formula.
  simp [forward, forwardCoord, CompleteGraphEdge.castSuccPair]

/-- The symmetric matrix reconstructed from cut coordinates, with diagonal entries read
from last-vertex edges and off-diagonal entries given by the half-sum-minus-edge formula. -/
noncomputable def inverseMatrix (n : ℕ) (y : complete_graph_edges (n + 1) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦
    if hij : i = j then
      y (CompleteGraphEdge.toLast n i)
    else
      (1 / 2 : ℝ) *
        (y (CompleteGraphEdge.toLast n i) + y (CompleteGraphEdge.toLast n j) -
          y (CompleteGraphEdge.castSuccPair i j hij))

/-- The inverse matrix is symmetric. -/
theorem inverseMatrix_isSymm (n : ℕ) (y : complete_graph_edges (n + 1) → ℝ) :
    (inverseMatrix n y).IsSymm := by
  -- The diagonal branch is obvious, and the off-diagonal branch is symmetric because internal
  -- edges are unordered.
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp [inverseMatrix]
  · have hji : j ≠ i := fun h => hij h.symm
    simp [inverseMatrix, hij, hji, CompleteGraphEdge.castSuccPair_swap hij, add_comm]

/-- The inverse matrix belongs to the symmetric correlation-coordinate
space. -/
theorem inverseMatrix_mem (n : ℕ)
    (y : complete_graph_edges (n + 1) → ℝ) :
    inverseMatrix n y ∈
      selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :=
  RealSymmetricMatrixSpace.mem_iff_isSymm.mpr (inverseMatrix_isSymm n y)

/-- The inverse map from cut coordinates back to correlation coordinates.
-/
noncomputable def inverse (n : ℕ) (y : complete_graph_edges (n + 1) → ℝ) :
    RealSymmetricMatrixSpace.Space n :=
  ⟨inverseMatrix n y, inverseMatrix_mem n y⟩

/-- The inverse map recovers diagonal entries from edges to the last
vertex. -/
theorem inverse_diag (n : ℕ) (y : complete_graph_edges (n + 1) → ℝ)
    (i : Fin n) :
    inverse n y i i = y (CompleteGraphEdge.toLast n i) := by
  -- The diagonal branch of the inverse formula is exactly the edge-to-last coordinate.
  simp [inverse, inverseMatrix]

/-- The inverse map recovers off-diagonal entries by the
half-sum-minus-edge formula. -/
theorem inverse_offdiag (n : ℕ) (y : complete_graph_edges (n + 1) → ℝ)
    (i j : Fin n) (hij : i ≠ j) :
    inverse n y i j =
      (1 / 2 : ℝ) *
        (y (CompleteGraphEdge.toLast n i) + y (CompleteGraphEdge.toLast n j) -
          y (CompleteGraphEdge.castSuccPair i j hij)) := by
  -- Off the diagonal, the inverse map uses the affine reconstruction formula directly.
  simp [inverse, inverseMatrix, hij]

/-- The forward map is additive. -/
theorem forward_map_add (n : ℕ) (x z : RealSymmetricMatrixSpace.Space n) :
    forward n (x + z) = forward n x + forward n z := by
  -- Every edge coordinate is either diagonal-to-last or internal, so the pointwise formula is
  -- linear on each case.
  ext e
  rcases CompleteGraphEdge.lastCases (n := n) e with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · rw [Pi.add_apply, forward_toLast, forward_toLast,
      forward_toLast]
    rfl
  · rw [Pi.add_apply, forward_castSuccPair, forward_castSuccPair,
      forward_castSuccPair]
    simp
    ring_nf

/-- The forward map commutes with scalar multiplication. -/
theorem forward_map_smul (n : ℕ) (a : ℝ) (x : RealSymmetricMatrixSpace.Space n) :
    forward n (a • x) = a • forward n x := by
  -- The same edge-by-edge coordinate formulas are homogeneous.
  ext e
  rcases CompleteGraphEdge.lastCases (n := n) e with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · rw [Pi.smul_apply, forward_toLast, forward_toLast]
    rfl
  · rw [Pi.smul_apply, forward_castSuccPair, forward_castSuccPair]
    simp
    ring_nf

/-- Applying the inverse after the forward map returns the original
correlation matrix. -/
theorem leftInverse (n : ℕ) :
    Function.LeftInverse (inverse n) (forward n) := by
  intro x
  -- We recover the original matrix entrywise from the diagonal and internal-edge formulas.
  apply Subtype.ext
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [inverse_diag, forward_toLast]
  · rw [inverse_offdiag n (forward n x) i j hij]
    rw [forward_toLast, forward_toLast,
      forward_castSuccPair]
    ring

/-- Applying the forward map after the inverse map returns the original
cut-coordinate vector. -/
theorem rightInverse (n : ℕ) :
    Function.RightInverse (inverse n) (forward n) := by
  intro y
  -- Every edge coordinate is reconstructed from the inverse matrix by the coordinate formulas.
  funext e
  rcases CompleteGraphEdge.lastCases (n := n) e with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · rw [forward_toLast, inverse_diag]
  · rw [forward_castSuccPair, inverse_diag,
      inverse_diag, inverse_offdiag n y i j hij]
    ring

/-- The explicit linear equivalence between correlation coordinates and cut
coordinates. -/
noncomputable def linearEquiv (n : ℕ) :
    RealSymmetricMatrixSpace.Space n ≃ₗ[ℝ] (complete_graph_edges (n + 1) → ℝ) where
  toFun := forward n
  invFun := inverse n
  left_inv := leftInverse n
  right_inv := rightInverse n
  map_add' := forward_map_add n
  map_smul' := forward_map_smul n

/-- The explicit linear equivalence sends the edge to the last vertex to
the corresponding diagonal matrix entry. -/
theorem linearEquiv_apply_toLast (n : ℕ) (x : RealSymmetricMatrixSpace.Space n)
    (i : Fin n) :
    linearEquiv n x (CompleteGraphEdge.toLast n i) = x i i := by
  -- This is exactly the forward edge-to-last coordinate formula.
  exact forward_toLast n x i

/-- The explicit linear equivalence sends an internal edge to
`xᵢᵢ + xⱼⱼ - 2 xᵢⱼ`. -/
theorem linearEquiv_apply_castSuccPair {n : ℕ} (x : RealSymmetricMatrixSpace.Space n)
    (i j : Fin n) (hij : i ≠ j) :
    linearEquiv n x (CompleteGraphEdge.castSuccPair i j hij) = x i i + x j j - 2 * x i j := by
  -- This is exactly the forward internal-edge coordinate formula.
  exact forward_castSuccPair x i j hij

/-- The inverse linear equivalence reads the diagonal from edges to the
last vertex. -/
theorem linearEquiv_symm_apply_diag (n : ℕ)
    (y : complete_graph_edges (n + 1) → ℝ) (i : Fin n) :
    (linearEquiv n).symm y i i = y (CompleteGraphEdge.toLast n i) := by
  -- The inverse equivalence is definitionally the inverse reconstruction map.
  exact inverse_diag n y i

/-- The inverse linear equivalence uses the off-diagonal
half-sum-minus-edge formula. -/
theorem linearEquiv_symm_apply_offdiag (n : ℕ)
    (y : complete_graph_edges (n + 1) → ℝ) (i j : Fin n) (hij : i ≠ j) :
    (linearEquiv n).symm y i j =
      (1 / 2 : ℝ) *
        (y (CompleteGraphEdge.toLast n i) + y (CompleteGraphEdge.toLast n j) -
          y (CompleteGraphEdge.castSuccPair i j hij)) := by
  -- The inverse equivalence is definitionally the inverse reconstruction map.
  exact inverse_offdiag n y i j hij

/-- The explicit equivalence sends every correlation vertex to a cut
vertex and reaches every cut vertex. -/
theorem image_vertices (n : ℕ) :
    linearEquiv n '' CorrelationPolytope.vertices n = CompleteGraphCut.vertices (n + 1) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with ⟨S, rfl⟩
    -- The forward direction uses the lifted subset `S.map Fin.castSuccEmb`.
    refine ⟨S.map Fin.castSuccEmb, ?_⟩
    ext e
    rcases CompleteGraphEdge.lastCases (n := n) e with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
    · rw [linearEquiv_apply_toLast]
      have hedge :
          completeGraphCutIncidenceVector (S.map Fin.castSuccEmb) (CompleteGraphEdge.toLast n i) =
            if (i.castSucc ∈ S.map Fin.castSuccEmb) = (Fin.last n ∈ S.map Fin.castSuccEmb) then
              0
            else
              1 := by
        simpa [CompleteGraphEdge.toLast] using
          (completeGraphCutIncidenceVector_apply_pair (S.map Fin.castSuccEmb) i.castSucc (Fin.last n)
            (CompleteGraphEdge.toLast_not_isDiag n i))
      rw [CorrelationPolytope.vertex_apply_diag]
      calc
        (fun W ↦ completeGraphCutIncidenceVector W) (S.map Fin.castSuccEmb) (CompleteGraphEdge.toLast n i)
            = if (i.castSucc ∈ S.map Fin.castSuccEmb) = (Fin.last n ∈ S.map Fin.castSuccEmb) then
                0
              else
                1 := by
                  simpa using hedge
        _ = if i ∈ S then (1 : ℝ) else 0 := by
              by_cases hi : i ∈ S
              · simp [hi]
              · simp [hi]
    · rw [linearEquiv_apply_castSuccPair]
      have hinter :
          completeGraphCutIncidenceVector (S.map Fin.castSuccEmb) (CompleteGraphEdge.castSuccPair i j hij) =
            if (i.castSucc ∈ S.map Fin.castSuccEmb) = (j.castSucc ∈ S.map Fin.castSuccEmb) then
              0
            else
              1 := by
        simpa [CompleteGraphEdge.castSuccPair] using
          (completeGraphCutIncidenceVector_apply_pair (S.map Fin.castSuccEmb) i.castSucc j.castSucc
            (CompleteGraphEdge.castSuccPair_not_isDiag hij))
      rw [CorrelationPolytope.vertex_apply_diag, CorrelationPolytope.vertex_apply_diag,
        CorrelationPolytope.vertex_apply]
      calc
        (fun W ↦ completeGraphCutIncidenceVector W) (S.map Fin.castSuccEmb) (CompleteGraphEdge.castSuccPair i j hij)
            = if (i.castSucc ∈ S.map Fin.castSuccEmb) = (j.castSucc ∈ S.map Fin.castSuccEmb) then
                0
              else
                1 := by
                  simpa using hinter
        _ = (if i ∈ S then (1 : ℝ) else 0) + (if j ∈ S then (1 : ℝ) else 0) -
              2 * ((if i ∈ S then (1 : ℝ) else 0) * (if j ∈ S then (1 : ℝ) else 0)) := by
              by_cases hi : i ∈ S
              · by_cases hj : j ∈ S
                · norm_num [hi, hj]
                · simp [hi, hj]
              · by_cases hj : j ∈ S
                · simp [hi, hj]
                · simp [hi, hj]
  · rintro ⟨W, rfl⟩
    let W0 : Finset (Fin (n + 1)) :=
      if Fin.last n ∈ W then Finset.univ \ W else W
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ i.castSucc ∈ W0
    have hcut : completeGraphCutIncidenceVector W0 = completeGraphCutIncidenceVector W := by
      -- Normalizing by complement removes the last vertex without changing the cut.
      by_cases hlast : Fin.last n ∈ W
      · simp [W0, hlast, completeGraphCutIncidenceVector_compl]
      · simp [W0, hlast]
    have hlast0 : Fin.last n ∉ W0 := by
      -- By construction, the normalized cut does not contain the last vertex.
      by_cases hlast : Fin.last n ∈ W
      · simp [W0, hlast]
      · simp [W0, hlast]
    have hpreimage :
        inverse n (completeGraphCutIncidenceVector W0) = CorrelationPolytope.vertex S := by
      -- The inverse formulas reconstruct exactly the rank-one correlation matrix of the normalized
      -- subset `S`.
      apply Subtype.ext
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [inverse_diag, CorrelationPolytope.vertex_apply_diag]
        rw [CompleteGraphEdge.toLast]
        rw [completeGraphCutIncidenceVector_apply_pair W0 i.castSucc (Fin.last n) (CompleteGraphEdge.toLast_not_isDiag n i)]
        by_cases hi : i.castSucc ∈ W0
        · simp [S, hlast0, hi]
        · simp [S, hlast0, hi]
      · rw [inverse_offdiag n (completeGraphCutIncidenceVector W0) i j hij,
            CorrelationPolytope.vertex_apply]
        rw [CompleteGraphEdge.toLast]
        rw [completeGraphCutIncidenceVector_apply_pair W0 i.castSucc (Fin.last n)
          (CompleteGraphEdge.toLast_not_isDiag n i)]
        rw [CompleteGraphEdge.toLast]
        rw [completeGraphCutIncidenceVector_apply_pair W0 j.castSucc (Fin.last n)
          (CompleteGraphEdge.toLast_not_isDiag n j)]
        rw [CompleteGraphEdge.castSuccPair]
        rw [completeGraphCutIncidenceVector_apply_pair W0 i.castSucc j.castSucc
          (CompleteGraphEdge.castSuccPair_not_isDiag hij)]
        by_cases hi : i.castSucc ∈ W0
        · by_cases hj : j.castSucc ∈ W0
          · norm_num [S, hlast0, hi, hj]
          · norm_num [S, hlast0, hi, hj]
        · by_cases hj : j.castSucc ∈ W0
          · norm_num [S, hlast0, hi, hj]
          · norm_num [S, hlast0, hi, hj]
    have himage :
        linearEquiv n (CorrelationPolytope.vertex S) = completeGraphCutIncidenceVector W0 := by
      -- After identifying the inverse image, apply the right-inverse identity.
      rw [← hpreimage]
      simpa [linearEquiv] using
        rightInverse n (completeGraphCutIncidenceVector W0)
    refine ⟨CorrelationPolytope.vertex S, ⟨S, rfl⟩, ?_⟩
    -- Replacing `W` by the normalized `W0` does not change the cut-incidence vector.
    simpa [hcut] using himage

/-- The explicit equivalence maps the whole correlation polytope onto the
cut polytope. -/
theorem image_polytope (n : ℕ) :
    linearEquiv n '' CorrelationPolytope.polytope n = CompleteGraphCut.polytope (n + 1) := by
  -- The source and target polytopes are convex hulls of the corresponding vertex sets, and linear
  -- maps commute with convex hulls.
  simpa [CorrelationPolytope.polytope_eq_convexHull, CompleteGraphCut.polytope,
    image_vertices] using
    (LinearMap.image_convexHull (linearEquiv n).toLinearMap
      (CorrelationPolytope.vertices n))

/-- For every `n`, a real linear equivalence maps the correlation polytope on `Fin n`
onto the cut polytope on `Fin (n + 1)`. -/
theorem exists_linearEquiv (n : ℕ) :
    ∃ e : RealSymmetricMatrixSpace.Space n ≃ₗ[ℝ] (complete_graph_edges (n + 1) → ℝ),
      e '' CorrelationPolytope.polytope n = CompleteGraphCut.polytope (n + 1) := by
  -- The explicit coordinate equivalence carries generators of one polytope exactly to generators
  -- of the other.
  exact ⟨linearEquiv n, image_polytope n⟩

/-- The linear equivalence taking the correlation polytope onto the cut polytope reads
diagonal entries at last-vertex edges and gives `xᵢᵢ + xⱼⱼ - 2 xᵢⱼ` at internal edges. -/
theorem exists_linearEquiv_apply (n : ℕ) :
    ∃ e : RealSymmetricMatrixSpace.Space n ≃ₗ[ℝ] (complete_graph_edges (n + 1) → ℝ),
      e '' CorrelationPolytope.polytope n = CompleteGraphCut.polytope (n + 1) ∧
      (∀ x : RealSymmetricMatrixSpace.Space n, ∀ i : Fin n, e x (CompleteGraphEdge.toLast n i) = x i i) ∧
      (∀ x : RealSymmetricMatrixSpace.Space n, ∀ i j : Fin n, ∀ hij : i ≠ j,
        e x (CompleteGraphEdge.castSuccPair i j hij) = x i i + x j j - 2 * x i j) := by
  -- Reuse the explicit equivalence together with its two coordinate formulas.
  refine ⟨linearEquiv n, ?_⟩
  constructor
  · exact image_polytope n
  constructor
  · intro x i
    exact linearEquiv_apply_toLast n x i
  · intro x i j hij
    exact linearEquiv_apply_castSuccPair x i j hij

/-- The inverse of a linear equivalence taking the correlation polytope onto the cut
polytope recovers each diagonal entry from its last-vertex edge and each off-diagonal
entry by the half-sum-minus-edge formula. -/
theorem exists_linearEquiv_symm_apply (n : ℕ) :
    ∃ e : RealSymmetricMatrixSpace.Space n ≃ₗ[ℝ] (complete_graph_edges (n + 1) → ℝ),
      e '' CorrelationPolytope.polytope n = CompleteGraphCut.polytope (n + 1) ∧
      (∀ y : complete_graph_edges (n + 1) → ℝ, ∀ i : Fin n,
        e.symm y i i = y (CompleteGraphEdge.toLast n i)) ∧
      (∀ y : complete_graph_edges (n + 1) → ℝ, ∀ i j : Fin n, ∀ hij : i ≠ j,
        e.symm y i j =
          (1 / 2 : ℝ) *
            (y (CompleteGraphEdge.toLast n i) + y (CompleteGraphEdge.toLast n j) -
          y (CompleteGraphEdge.castSuccPair i j hij))) := by
  -- The same explicit equivalence packages the inverse coordinate formulas as well.
  refine ⟨linearEquiv n, ?_⟩
  constructor
  · exact image_polytope n
  constructor
  · intro y i
    exact linearEquiv_symm_apply_diag n y i
  · intro y i j hij
    exact linearEquiv_symm_apply_offdiag n y i j hij

end ReasLib.Optimization.IntegerProgramming.CorrelationCut
