/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Edge-indexed incidence matrices

`SimpleGraph.edgeIncMatrix` is the unsigned incidence matrix with one
column for each edge of the graph. In an integer submatrix obtained by
restricting the rows, a column has a one at each retained endpoint of
its edge and zeros elsewhere.

Graph isomorphisms preserve vertex-edge incidence. Reindexing by the
induced vertex and edge equivalences therefore preserves the matrix.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.4.
-/

public section

universe u

namespace SimpleGraph

/-- The unsigned vertex-by-edge incidence matrix, obtained from `G.incMatrix R` by restricting the
columns to the actual edges of `G`. -/
abbrev edgeIncMatrix {V : Type u} (G : SimpleGraph V)
    (R : Type*) [Zero R] [One R] [DecidableEq V] [DecidableRel G.Adj] :
    Matrix V G.edgeSet R :=
  (G.incMatrix R).submatrix id Subtype.val

variable {V : Type u}

/-- Under a graph isomorphism, an edge is incident to a vertex exactly when
its image edge is incident to the image vertex. -/
lemma Iso.mapEdgeSet_mem_incidenceSet_iff {G : SimpleGraph V} {W : Type*} {G' : SimpleGraph W}
    (f : G ≃g G') {v : V} {e : G.edgeSet} :
    ↑(f.mapEdgeSet e) ∈ G'.incidenceSet (f v) ↔ ↑e ∈ G.incidenceSet v := by
  -- Rewrite incidence against an edge-set element to plain membership in the underlying pair.
  rw [SimpleGraph.edge_mem_incidenceSet_iff, SimpleGraph.edge_mem_incidenceSet_iff]
  change f v ∈ Sym2.map f (↑e : Sym2 V) ↔ v ∈ (↑e : Sym2 V)
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨w, hw, hwv⟩
    simpa [f.injective hwv] using hw
  · intro hv
    exact ⟨v, hv, rfl⟩

variable [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A row-submatrix entry is nonzero exactly when the chosen row vertex is
incident to the chosen edge. -/
lemma edgeIncMatrix_submatrix_ne_zero_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (row : ι ↪ V) {i : ι} {e : G.edgeSet} :
    ((G.edgeIncMatrix ℤ).submatrix row id) i e ≠ 0 ↔ (e : Sym2 V) ∈ G.incidenceSet (row i) := by
  -- Unfold the restricted incidence entry and rewrite `≠ 0` via the incidence-set criterion.
  rw [SimpleGraph.edgeIncMatrix, Matrix.submatrix_apply, Matrix.submatrix_apply]
  constructor
  · intro h
    by_contra hmem
    exact h ((G.incMatrix_apply_eq_zero_iff (R := ℤ) (a := row i) (e := (e : Sym2 V))).2 hmem)
  · intro h
    exact fun hzero ↦ ((G.incMatrix_apply_eq_zero_iff (R := ℤ) (a := row i) (e := (e : Sym2 V))).1 hzero) h

/-- A nonzero entry in a row-restricted edge-incidence matrix is
necessarily equal to `1`. -/
lemma edgeIncMatrix_submatrix_eq_one_of_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (row : ι ↪ V) {i : ι} {e : G.edgeSet}
    (h : ((G.edgeIncMatrix ℤ).submatrix row id) i e ≠ 0) :
    ((G.edgeIncMatrix ℤ).submatrix row id) i e = 1 := by
  -- Incidence matrix entries are `1` exactly at incident vertices.
  rw [SimpleGraph.edgeIncMatrix, Matrix.submatrix_apply, Matrix.submatrix_apply]
  exact
    G.incMatrix_of_mem_incidenceSet (R := ℤ)
      ((edgeIncMatrix_submatrix_ne_zero_iff (G := G) row).1 h)

/-- A nonzero row-submatrix entry forces the row vertex to be one of the
two endpoints of the edge indexing that column. -/
lemma edgeIncMatrix_submatrix_mem_edge_of_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (row : ι ↪ V) {i : ι} {e : G.edgeSet}
    (h : ((G.edgeIncMatrix ℤ).submatrix row id) i e ≠ 0) :
    row i ∈ (e : Sym2 V) := by
  -- Convert the nonzero entry to incidence-set membership, then read that as endpoint membership.
  exact
    (G.edge_mem_incidenceSet_iff (a := row i) (e := e)).1
      ((edgeIncMatrix_submatrix_ne_zero_iff (G := G) row).1 h)

/-- The row indexed by one endpoint of an edge contributes `1` in the
corresponding edge column. -/
lemma edgeIncMatrix_submatrix_apply_left
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (row : ι ↪ V) {i j : ι} (hij : G.Adj (row i) (row j)) :
    ((G.edgeIncMatrix ℤ).submatrix row id) i ⟨s(row i, row j), hij⟩ = 1 := by
  -- The edge column is incident to its left endpoint by definition.
  rw [SimpleGraph.edgeIncMatrix, Matrix.submatrix_apply, Matrix.submatrix_apply]
  exact
    G.incMatrix_of_mem_incidenceSet (R := ℤ)
      ((G.mk'_mem_incidenceSet_left_iff (a := row i) (b := row j)).2 hij)

/-- The row indexed by the other endpoint of an edge also contributes `1`
in the corresponding edge column. -/
lemma edgeIncMatrix_submatrix_apply_right
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (row : ι ↪ V) {i j : ι} (hij : G.Adj (row i) (row j)) :
    ((G.edgeIncMatrix ℤ).submatrix row id) j ⟨s(row i, row j), hij⟩ = 1 := by
  -- The same edge column is incident to its right endpoint as well.
  rw [SimpleGraph.edgeIncMatrix, Matrix.submatrix_apply, Matrix.submatrix_apply]
  exact
    G.incMatrix_of_mem_incidenceSet (R := ℤ)
      ((G.mk'_mem_incidenceSet_right_iff (a := row i) (b := row j)).2 hij)

/-- Rows other than the two endpoints of an edge contribute `0` in that
edge column. -/
lemma edgeIncMatrix_submatrix_apply_of_ne_endpoints
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (row : ι ↪ V) {i j k : ι} (hij : G.Adj (row i) (row j))
    (hki : k ≠ i) (hkj : k ≠ j) :
    ((G.edgeIncMatrix ℤ).submatrix row id) k ⟨s(row i, row j), hij⟩ = 0 := by
  -- A different row vertex is not incident to the edge joining `row i` and `row j`.
  rw [SimpleGraph.edgeIncMatrix, Matrix.submatrix_apply, Matrix.submatrix_apply]
  refine G.incMatrix_of_notMem_incidenceSet (R := ℤ) ?_
  simpa using
    (show s(row i, row j) ∉ G.incidenceSet (row k) from by
      rw [G.mk'_mem_incidenceSet_iff]
      simp [hij, row.injective.ne hki, row.injective.ne hkj])

/-- The edge-indexed incidence matrix is preserved entrywise by a graph isomorphism after
transporting the row and column indices. -/
lemma edgeIncMatrix_apply_iso {W : Type*} [DecidableEq W] {G' : SimpleGraph W}
    [DecidableRel G'.Adj] (f : G ≃g G') (R : Type*) [Zero R] [One R] (v : V) (e : G.edgeSet) :
    G.edgeIncMatrix R v e = G'.edgeIncMatrix R (f v) (f.mapEdgeSet e) := by
  change G.incMatrix R v (e : Sym2 V) = G'.incMatrix R (f v) (f.mapEdgeSet e : Sym2 W)
  rw [SimpleGraph.incMatrix_apply', SimpleGraph.incMatrix_apply']
  simp only [f.mapEdgeSet_mem_incidenceSet_iff]

/-- Reindexing the edge-indexed incidence matrix by the inverse vertex and edge equivalences
of a graph isomorphism yields the target graph's edge-indexed incidence matrix. -/
lemma edgeIncMatrix_submatrix_iso_eq {W : Type*} [DecidableEq W] {G' : SimpleGraph W}
    [DecidableRel G'.Adj] (f : G ≃g G') (R : Type*) [Zero R] [One R] :
    (G.edgeIncMatrix R).submatrix f.toEquiv.symm f.mapEdgeSet.symm = G'.edgeIncMatrix R := by
  ext v e
  rw [Matrix.submatrix_apply, edgeIncMatrix_apply_iso G f R]
  change G'.edgeIncMatrix R (f.toEquiv (f.toEquiv.symm v))
    (f.mapEdgeSet (f.mapEdgeSet.symm e)) = G'.edgeIncMatrix R v e
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end SimpleGraph
