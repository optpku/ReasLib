/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Combinatorics.SimpleGraph.Incidence
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.SetTheory.Cardinal.Finite
import ReasLib.Combinatorics.SimpleGraph.Hamiltonian
import ReasLib.Combinatorics.SimpleGraph.Unicyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Determinants of unsigned incidence matrices

The integer vertex-edge incidence matrix of an odd cycle has determinant of
absolute value two under any bijection between vertices and edges. Indexing a
leaf's unique incident edge by that leaf allows expansion along its row, leaving
the incidence determinant for the graph with the leaf deleted.

For a finite connected non-bipartite graph with equally many edges and vertices,
leaf deletion reduces the absolute determinant to the odd-cycle case. Thus the
determinant is always `2` or `-2`, with the sign depending on the indexing.
-/

public section

open Matrix

universe u

namespace SimpleGraph

variable {V : Type u}

section OddCycle

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

variable {n : ℕ}

/-- Consecutive vertices in a cycle graph are adjacent. -/
private lemma cycle_edge_by_index_adj (hcycle_len : 3 ≤ n) (j : Fin n) :
    (cycleGraph n).Adj j (finRotate n j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hcycle_len
  -- Consecutive vertices differ by one in the cycle graph.
  rw [SimpleGraph.cycleGraph_adj']
  right
  rw [finRotate_apply]
  simp [Nat.mod_eq_of_lt (by omega : 1 < 3 + m)]

/-- The canonical edge ordering of `cycleGraph n`: the `j`th edge joins `j` to `j + 1`. -/
private def cycle_edge_by_index (hcycle_len : 3 ≤ n) (j : Fin n) : (cycleGraph n).edgeSet :=
  ⟨s(j, finRotate n j), cycle_edge_by_index_adj hcycle_len j⟩

/-- The canonical cycle edge is incident exactly to its two endpoints. -/
private lemma cycle_edge_by_index_mem_incidenceSet_iff (hcycle_len : 3 ≤ n) (i j : Fin n) :
    ↑(cycle_edge_by_index hcycle_len j) ∈ (cycleGraph n).incidenceSet i ↔
      i = j ∨ i = finRotate n j := by
  -- The edge is literally the unordered pair `{j, j + 1}`.
  rw [SimpleGraph.edge_mem_incidenceSet_iff]
  simpa [cycle_edge_by_index] using (Sym2.mem_iff : i ∈ s(j, finRotate n j) ↔ _)

/-- A two-step rotation on `Fin (m + 3)` has no fixed points. -/
private lemma cycle_edge_by_index_two_step_ne {m : ℕ} (j : Fin (m + 3)) :
    finRotate (m + 3) (finRotate (m + 3) j) ≠ j := by
  intro h
  let two : Fin (m + 3) := ⟨2, by omega⟩
  -- Rewrite the double rotation as addition by `2` in the cyclic order.
  have hcycle : j + two = j := by
    change finCycle two j = j
    calc
      finCycle two j = ((finRotate (m + 3))^[2]) j := by
        rw [finCycle_eq_finRotate_iterate]
      _ = finRotate (m + 3) (finRotate (m + 3) j) := rfl
      _ = j := h
  have hval : (j + two).val = j.val := congrArg Fin.val hcycle
  rw [Fin.val_add_eq_ite] at hval
  by_cases hwrap : m + 3 ≤ j.val + two.val
  · simp [hwrap, two] at hval
    omega
  · simp [hwrap, two] at hval

/-- The canonical edge ordering of a cycle is injective, hence
bijection after counting edges. -/
private lemma cycle_edge_by_index_injective (hcycle_len : 3 ≤ n) :
    Function.Injective (cycle_edge_by_index (n := n) hcycle_len) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hcycle_len
  have hn : n = m + 3 := by omega
  subst hn
  intro j k hjk

  have hs : s(j, finRotate (m + 3) j) = s(k, finRotate (m + 3) k) := by
    exact congrArg Subtype.val hjk
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨hjk', _⟩ | ⟨hjk', hkj'⟩
  · exact hjk'
  · have htwo : finRotate (m + 3) (finRotate (m + 3) j) = j := by
      calc
        finRotate (m + 3) (finRotate (m + 3) j) = finRotate (m + 3) k := by
          rw [hkj']
        _ = j := hjk'.symm
    exfalso
    exact (cycle_edge_by_index_two_step_ne j) htwo

/-- A cycle with at least three vertices has as many edges as vertices. -/
private lemma cycle_edge_by_index_card_edgeSet (hcycle_len : 3 ≤ n) :
    Fintype.card ((cycleGraph n).edgeSet) = n := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hcycle_len
  have hn : n = m + 3 := by omega
  subst hn
  have hdeg : ∀ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 := by
    intro v
    simpa using (SimpleGraph.cycleGraph_degree_three_le (n := m) (v := v))
  -- The degree-sum formula identifies the total degree with twice the number of edges.
  have hdouble : 2 * Fintype.card ((cycleGraph (m + 3)).edgeSet) = 2 * (m + 3) := by
    calc
      2 * Fintype.card ((cycleGraph (m + 3)).edgeSet) =
          ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v := by
            calc
              _ = 2 * (cycleGraph (m + 3)).edgeFinset.card := by
                rw [(cycleGraph (m + 3)).edgeFinset_card]
              _ = ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v := by
                symm
                exact (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
      _ = 2 * (m + 3) := by
        simp [hdeg, Fintype.card_fin, two_mul]
        ring
  omega

/-- The consecutive-edge map is a bijection from `Fin n` to the edge set
of the cycle graph. -/
private lemma cycle_edge_by_index_bijective (hcycle_len : 3 ≤ n) :
    Function.Bijective (cycle_edge_by_index (n := n) hcycle_len) := by
  -- Combine injectivity with the edge-count equality from the cycle degree sum.
  exact
    (Fintype.bijective_iff_injective_and_card (cycle_edge_by_index (n := n) hcycle_len)).2
      ⟨cycle_edge_by_index_injective (n := n) hcycle_len,
        by simpa using (cycle_edge_by_index_card_edgeSet (n := n) hcycle_len).symm⟩

/-- The explicit edge ordering of a cycle graph. -/
private noncomputable def cycle_edge_equiv (hcycle_len : 3 ≤ n) : Fin n ≃ (cycleGraph n).edgeSet :=
  Equiv.ofBijective _ (cycle_edge_by_index_bijective (n := n) hcycle_len)

/-- Rotating a non-last `Fin` index sends `castSucc i` to `i.succ`. -/
private lemma finRotate_castSucc (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ := by
  apply Fin.ext
  have hne_last : i.castSucc ≠ Fin.last n := Fin.ne_last_of_lt i.castSucc_lt_last
  rw [coe_finRotate, if_neg hne_last]
  simp

/-- The standard square cycle-incidence matrix with columns indexed by consecutive edges. -/
private def cycle_square_matrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ if i = j ∨ i = finRotate n j then 1 else 0

/-- Under the canonical edge ordering, the cycle incidence matrix is the
standard band matrix with ones on the diagonal and subdiagonal, with the wrap-around entry in the
top-right corner. -/
private lemma cycle_incidence_square_eq_cycle_square_matrix (hcycle_len : 3 ≤ n) :
    ((cycleGraph n).edgeIncMatrix ℤ).submatrix id (cycle_edge_equiv (n := n) hcycle_len) =
      cycle_square_matrix n := by
  ext i j
  -- Under the consecutive edge ordering, each column is the incidence indicator of `{j, j + 1}`.
  rw [SimpleGraph.edgeIncMatrix, Matrix.submatrix_apply, Matrix.submatrix_apply,
    SimpleGraph.incMatrix_apply']
  simp [cycle_square_matrix, cycle_edge_equiv, cycle_edge_by_index_mem_incidenceSet_iff]

/-- In the standard cycle matrix, the first row is supported only in the
first and last columns. -/
private lemma cycle_square_matrix_first_row_zero_off_endpoints {m : ℕ} {j : Fin (m + 2)}
    (hj0 : j ≠ 0) (hjlast : j ≠ Fin.last (m + 1)) :
    cycle_square_matrix (m + 2) 0 j = 0 := by
  -- Away from the two endpoint columns, neither defining disjunct for a `1` entry can occur.
  rw [cycle_square_matrix]
  apply if_neg
  rintro (hdiag | hrotate)
  · exact hj0 hdiag.symm
  · have hval : (0 : ℕ) = (finRotate (m + 2) j : ℕ) := congrArg Fin.val hrotate
    rw [coe_finRotate] at hval
    simp [hjlast] at hval

/-- Above the diagonal, the first Laplace minor has zero entries. -/
private lemma cycle_square_matrix_minor_zero_lower_entry_vanishes_above_diagonal
    {n : ℕ} {i j : Fin n} (hij : i < j) :
    ((cycle_square_matrix (n + 1)).submatrix Fin.succ Fin.succ) i j = 0 := by
  -- Above the diagonal, the lower minor misses both the diagonal and rotated branches.
  rw [Matrix.submatrix_apply, cycle_square_matrix]
  apply if_neg
  rintro (hdiag | hrotate)
  · exact hij.ne ((Fin.succ_injective _) hdiag)
  · have hval : (i.succ : ℕ) = (finRotate (n + 1) j.succ : ℕ) := congrArg Fin.val hrotate
    rw [coe_finRotate] at hval
    by_cases hjlast : j.succ = Fin.last n
    · simp [hjlast] at hval
    · simp [hjlast, Fin.val_succ] at hval
      omega

/-- Below the diagonal, the second Laplace minor has zero entries. -/
private lemma cycle_square_matrix_minor_last_upper_entry_vanishes_below_diagonal
    {n : ℕ} {i j : Fin n} (hij : j < i) :
    ((cycle_square_matrix (n + 1)).submatrix Fin.succ Fin.castSucc) i j = 0 := by

  rw [Matrix.submatrix_apply, cycle_square_matrix, finRotate_castSucc]
  apply if_neg
  rintro (hdiag | hrotate)
  · have hval : i.val + 1 = j.val := by
      simpa using congrArg Fin.val hdiag
    omega
  · exact hij.ne (((Fin.succ_injective _) hrotate).symm)

/-- Removing the first row and first column from the standard cycle
matrix leaves a lower triangular matrix with diagonal entries `1`. -/
private lemma cycle_square_matrix_minor_zero_lower (n : ℕ) :
    ((cycle_square_matrix (n + 1)).submatrix Fin.succ Fin.succ).BlockTriangular OrderDual.toDual :=
  by
    -- The entrywise vanishing fact above the diagonal is now isolated in a stable helper lemma.
    intro i j hij
    simpa using
      cycle_square_matrix_minor_zero_lower_entry_vanishes_above_diagonal (n := n) (i := i) (j := j) hij

/-- Removing the first row and last column from the standard cycle
matrix leaves an upper triangular matrix with diagonal entries `1`. -/
private lemma cycle_square_matrix_minor_last_upper (n : ℕ) :
    ((cycle_square_matrix (n + 1)).submatrix Fin.succ Fin.castSucc).BlockTriangular id := by
  -- The second Laplace minor is upper triangular because its below-diagonal entries all vanish.
  intro i j hij
  exact cycle_square_matrix_minor_last_upper_entry_vanishes_below_diagonal (n := n) hij

/-- Both Laplace-expansion minors of the standard cycle matrix have
determinant `1`. -/
private lemma cycle_square_matrix_minor_dets (n : ℕ) :
    ((cycle_square_matrix (n + 1)).submatrix Fin.succ Fin.succ).det = 1 ∧
      ((cycle_square_matrix (n + 1)).submatrix Fin.succ Fin.castSucc).det = 1 := by
  constructor
  · -- The first minor is lower triangular, so its determinant is the product of diagonal ones.
    rw [Matrix.det_of_lowerTriangular _ (cycle_square_matrix_minor_zero_lower n)]
    apply Fintype.prod_eq_one
    intro i
    simp [Matrix.submatrix_apply, cycle_square_matrix]
  · -- The second minor is upper triangular, and its diagonal ones come from the rotated branch.
    rw [Matrix.det_of_upperTriangular (cycle_square_matrix_minor_last_upper n)]
    apply Fintype.prod_eq_one
    intro i
    simp [Matrix.submatrix_apply, cycle_square_matrix]

/-- The standard cycle-incidence matrix has determinant
`1 + (-1)^(n - 1)`. -/
private lemma cycle_square_matrix_det (n : ℕ) (htwo : 2 ≤ n) :
    (cycle_square_matrix n).det = 1 + (-1 : ℤ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le htwo
  have hmain : (cycle_square_matrix (m + 2)).det = 1 + (-1 : ℤ) ^ (m + 1) := by
    have h00 : cycle_square_matrix (m + 2) 0 0 = 1 := by
      -- The `(0,0)` entry is on the diagonal.
      simp [cycle_square_matrix]
    have h0last : cycle_square_matrix (m + 2) 0 (Fin.last (m + 1)) = 1 := by
      -- The top-right corner is the wrap-around edge of the cycle.
      simp [cycle_square_matrix, finRotate_last]
    have hminor_zero :
        (((cycle_square_matrix (m + 2)).submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det) = 1 := by
      -- Deleting row `0` and column `0` gives the lower-triangular minor.
      simpa using (cycle_square_matrix_minor_dets (n := m + 1)).1
    have hminor_last :
        (((cycle_square_matrix (m + 2)).submatrix Fin.succ (Fin.last (m + 1)).succAbove).det) = 1 := by
      -- Deleting row `0` and the last column gives the upper-triangular minor.
      simpa using (cycle_square_matrix_minor_dets (n := m + 1)).2
    have hlastsucc : (Fin.last m).succ = Fin.last (m + 1) := by
      simp [Fin.succ_last]
    have h0tail : cycle_square_matrix (m + 2) 0 (Fin.last m).succ = 1 := by
      simpa [hlastsucc] using h0last
    have hminor_tail :
        (((cycle_square_matrix (m + 2)).submatrix Fin.succ (Fin.last m).succ.succAbove).det) = 1 := by
      simpa [hlastsucc] using hminor_last
    have htail :
        ∑ i : Fin (m + 1),
            (-1 : ℤ) ^ ((i.succ : Fin (m + 2)) : ℕ) * cycle_square_matrix (m + 2) 0 i.succ *
              (((cycle_square_matrix (m + 2)).submatrix Fin.succ i.succ.succAbove).det) =
          (-1 : ℤ) ^ (((Fin.last m).succ : Fin (m + 2)) : ℕ) *
            cycle_square_matrix (m + 2) 0 (Fin.last m).succ *
              (((cycle_square_matrix (m + 2)).submatrix Fin.succ (Fin.last m).succ.succAbove).det) := by
      -- Every summand except the last one vanishes because the first row has no interior support.
      refine Finset.sum_eq_single (Fin.last m) ?_ ?_
      · rintro i - hi
        have hi_last : i.succ ≠ Fin.last (m + 1) := by
          simpa using (Fin.succ_ne_last_iff i).2 hi
        have hrow :
            cycle_square_matrix (m + 2) 0 i.succ = 0 :=
          cycle_square_matrix_first_row_zero_off_endpoints (j := i.succ) (by simp) hi_last
        simp [hrow]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_univ _)
    -- Expand along the first row, then collapse to the two endpoint minors that can contribute.
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, htail, h00, hminor_zero, h0tail, hminor_tail]
    simp [Fin.succ_last]
  have hm2 : m + 2 = 2 + m := by omega
  calc
    (cycle_square_matrix (2 + m)).det = (cycle_square_matrix (m + 2)).det := by
      exact congrArg (fun k ↦ (cycle_square_matrix k).det) hm2.symm
    _ = 1 + (-1 : ℤ) ^ (m + 1) := hmain
    _ = 1 + (-1 : ℤ) ^ (2 + m - 1) := by
          rw [show m + 1 = 2 + m - 1 by omega]

/-- After transporting a cycle graph along an isomorphism and then
ordering its edges consecutively, the absolute determinant is the one of `cycle_square_matrix`. -/
private lemma abs_det_incidence_submatrix_eq_abs_cycle_square
    (σ : V ≃ G.edgeSet) {n : ℕ} (hcycle : G ≃g cycleGraph n) (hcycle_len : 3 ≤ n) :
    |((G.edgeIncMatrix ℤ).submatrix id σ).det| = |(cycle_square_matrix n).det| := by
  let ρ : Fin n ≃ V := hcycle.toEquiv.symm
  let κ : Fin n ≃ V :=
    ((cycle_edge_equiv (n := n) hcycle_len).trans hcycle.mapEdgeSet.symm).trans σ.symm
  -- Reindex rows by the cycle-graph isomorphism and columns by the consecutive edge ordering.
  have habs :
      |((((G.edgeIncMatrix ℤ).submatrix id σ).submatrix ρ κ).det)| =
        |(((G.edgeIncMatrix ℤ).submatrix id σ).det)| := by
    simpa [ρ, κ] using
      Matrix.abs_det_submatrix_equiv_equiv ρ κ ((G.edgeIncMatrix ℤ).submatrix id σ)
  have hsub :
      (((G.edgeIncMatrix ℤ).submatrix id σ).submatrix ρ κ) =
        (((G.edgeIncMatrix ℤ).submatrix ρ hcycle.mapEdgeSet.symm).submatrix id
          (cycle_edge_equiv (n := n) hcycle_len)) := by
    ext i j
    simp [ρ, κ, Matrix.submatrix_apply]
  calc
    |((G.edgeIncMatrix ℤ).submatrix id σ).det| =
        |((((G.edgeIncMatrix ℤ).submatrix id σ).submatrix ρ κ).det)| := habs.symm
    _ =
        |((((G.edgeIncMatrix ℤ).submatrix ρ hcycle.mapEdgeSet.symm).submatrix id
            (cycle_edge_equiv (n := n) hcycle_len)).det)| := by
          rw [hsub]
    _ = |(((cycleGraph n).edgeIncMatrix ℤ).submatrix id
          (cycle_edge_equiv (n := n) hcycle_len)).det| := by
          rw [SimpleGraph.edgeIncMatrix_submatrix_iso_eq G hcycle ℤ]
    _ = |(cycle_square_matrix n).det| := by
          rw [cycle_incidence_square_eq_cycle_square_matrix (n := n) hcycle_len]

/-- If `G` is isomorphic to an odd cycle of length at least three, its full integer
edge-incidence matrix has absolute determinant `2` under any vertex-to-edge indexing. -/
theorem edgeIncMatrix_abs_det_eq_two_of_odd_cycle
    (σ : V ≃ G.edgeSet) {n : ℕ} (hcycle : G ≃g cycleGraph n) (hcycle_len : 3 ≤ n)
    (hodd : Odd n) :
    |((G.edgeIncMatrix ℤ).submatrix id σ).det| = (2 : ℤ) :=
    by
      have hnm2 : 2 ≤ n := le_trans (by decide) hcycle_len
      have hEven : Even (n - 1) := by
        rcases hodd with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        omega
      -- Transport to the canonical cycle matrix and then evaluate its determinant by parity.
      calc
        |((G.edgeIncMatrix ℤ).submatrix id σ).det| = |(cycle_square_matrix n).det| := by
            exact abs_det_incidence_submatrix_eq_abs_cycle_square (G := G) σ hcycle hcycle_len
        _ = |1 + (-1 : ℤ) ^ (n - 1)| := by rw [cycle_square_matrix_det (n := n) hnm2]
        _ = 2 := by simp [hEven.neg_one_pow]

end OddCycle

/-- A cycle walk spanning a connected non-bipartite graph has length equal to the number
of vertices. -/
private lemma cycle_spanning_eq_length_eq_card {W : Type*} (H : SimpleGraph W)
    [Finite W] [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (hconn : H.Connected) (hnon : ¬ H.IsBipartite) {v : W} {p : H.Walk v v}
    (hpCycle : p.IsCycle) (hpSpan : p.toSubgraph.spanningCoe = H) :
    p.length = Fintype.card W := by
  -- The Hamiltonian-cycle normalization packages the vertex-count identity for the cycle length.
  exact
    (isHamiltonianCycle_of_spanning_eq (H := H) hconn hnon hpCycle hpSpan).length_eq

/-- Deleting the vertex `v` embeds an edge of the induced complement
graph back into an ambient edge of `H`. -/
private def induceComplSingletonEdgeEmbedding {W : Type*} (H : SimpleGraph W)
    [DecidableEq W] [DecidableRel H.Adj] (v : W) :
    (H.induce ({v}ᶜ : Set W)).edgeSet ↪ H.edgeSet :=
  -- Use the canonical induced-graph embedding and its induced edge-set map.
  (SimpleGraph.Embedding.induce ({v}ᶜ : Set W)).mapEdgeSet

/-- Every edge of the induced complement graph avoids the deleted
vertex in the ambient graph. -/
private lemma induceComplSingletonEdgeEmbedding_avoids_vertex {W : Type*} (H : SimpleGraph W)
    [DecidableEq W] [DecidableRel H.Adj] (v : W) (e : (H.induce ({v}ᶜ : Set W)).edgeSet) :
    v ∉ ((induceComplSingletonEdgeEmbedding H v e : H.edgeSet) : Sym2 W) := by
  intro hv
  rcases Sym2.mem_map.mp hv with ⟨w, hw, hwv⟩
  exact w.2 (by simpa using hwv)

/-- An ambient edge avoiding `v` can be reread as an edge of the
induced complement graph. -/
private noncomputable def ambientEdgeAvoidingVertexToInducedEdge {W : Type*} (H : SimpleGraph W)
    [DecidableEq W] [DecidableRel H.Adj] (v : W) :
    {e : H.edgeSet // v ∉ (e : Sym2 W)} → (H.induce ({v}ᶜ : Set W)).edgeSet := fun e ↦ by
  let a : {x : W // x ≠ v} := ⟨e.1.1.out.1, by
    intro hav
    have hv_mem : v ∈ (e.1 : Sym2 W) := by
      simpa [hav] using Sym2.out_fst_mem e.1.1
    exact e.2 hv_mem⟩
  let b : {x : W // x ≠ v} := ⟨e.1.1.out.2, by
    intro hbv
    have hv_mem : v ∈ (e.1 : Sym2 W) := by
      simpa [hbv] using Sym2.out_snd_mem e.1.1
    exact e.2 hv_mem⟩
  refine ⟨s(a, b), ?_⟩
  -- The ambient adjacency witnesses that the same unordered pair is an edge in the induced graph.
  have hab : H.Adj e.1.1.out.1 e.1.1.out.2 := by
    exact H.mem_edgeSet.mp (by simpa [e.1.1.out_eq] using e.1.2)
  exact ((H.induce ({v}ᶜ : Set W)).mem_edgeSet).2 <| by
    exact hab

/-- Embedding back the induced edge rebuilt from an avoiding ambient edge
returns the original ambient edge. -/
private lemma induceComplSingletonEdgeEmbedding_ambientEdgeAvoidingVertexToInducedEdge
    {W : Type*} (H : SimpleGraph W) [DecidableEq W] [DecidableRel H.Adj] (v : W)
    (e : {f : H.edgeSet // v ∉ (f : Sym2 W)}) :
    induceComplSingletonEdgeEmbedding H v
        (ambientEdgeAvoidingVertexToInducedEdge H v e) = e.1 := by
  apply Subtype.ext
  -- Rebuilding the induced edge from the concrete ambient endpoints gives back the same pair.
  change s(e.1.1.out.1, e.1.1.out.2) = e.1.1
  exact e.1.1.out_eq

/-- Deleting the vertex `v` identifies the induced edge set with the
ambient edges that avoid `v`. -/
private noncomputable def induceComplSingletonEdgeEquivAvoidingVertex {W : Type*}
    (H : SimpleGraph W)
    [DecidableEq W] [DecidableRel H.Adj] (v : W) :
    (H.induce ({v}ᶜ : Set W)).edgeSet ≃ {e : H.edgeSet // v ∉ (e : Sym2 W)} where
  toFun e :=
    ⟨induceComplSingletonEdgeEmbedding H v e,
      induceComplSingletonEdgeEmbedding_avoids_vertex H v e⟩
  invFun := ambientEdgeAvoidingVertexToInducedEdge H v
  left_inv := by
    intro e
    apply (induceComplSingletonEdgeEmbedding H v).injective
    -- Reduce the left inverse to the explicit right inverse on ambient avoiding edges.
    simpa using
      induceComplSingletonEdgeEmbedding_ambientEdgeAvoidingVertexToInducedEdge H v
        ⟨induceComplSingletonEdgeEmbedding H v e,
          induceComplSingletonEdgeEmbedding_avoids_vertex H v e⟩
  right_inv := by
    intro e
    apply Subtype.ext
    -- The ambient avoiding-edge subtype equality is exactly the underlying edge equality above.
    simpa using
      induceComplSingletonEdgeEmbedding_ambientEdgeAvoidingVertexToInducedEdge H v e

/-- Once the unique leaf edge is moved to the `v`-column, the remaining
column indices identify with the edges of the deleted-leaf graph. -/
noncomputable def leafTailEdgeEquiv {W : Type*} (H : SimpleGraph W) [DecidableEq W]
    [DecidableRel H.Adj] (σ : W ≃ H.edgeSet) {v : W} {e₀ : H.edgeSet}
    (hσ : σ v = e₀) (he₀ : v ∈ (e₀ : Sym2 W))
    (hunique : ∀ e : H.edgeSet, v ∈ (e : Sym2 W) → e = e₀) :
    {x : W // x ≠ v} ≃ (H.induce ({v}ᶜ : Set W)).edgeSet := by
  classical
  let tailAvoid : {x : W // x ≠ v} ≃ {e : H.edgeSet // v ∉ (e : Sym2 W)} :=
    { toFun := fun j ↦
        ⟨σ j.1, by
          intro hv
          have hEq : σ j.1 = e₀ := hunique (σ j.1) hv
          have hjv : j.1 = v := σ.injective (by simpa [hσ] using hEq)
          exact j.2 hjv⟩
      invFun := fun e ↦
        ⟨σ.symm e.1, by
          intro h
          have hEq : e.1 = e₀ := by
            simpa [hσ] using congrArg σ h
          exact e.2 (hEq ▸ he₀)⟩
      left_inv := by
        intro j
        apply Subtype.ext
        simp
      right_inv := by
        intro e
        apply Subtype.ext
        simp }
  exact tailAvoid.trans (induceComplSingletonEdgeEquivAvoidingVertex H v).symm

/-- Embedding the induced edge selected by `leafTailEdgeEquiv` recovers
the corresponding ambient edge indexed by the permuted column equivalence. -/
private lemma induceComplSingletonEdgeEmbedding_leafTailEdgeEquiv {W : Type*} (H : SimpleGraph W)
    [DecidableEq W] [DecidableRel H.Adj] (σ : W ≃ H.edgeSet) {v : W} {e₀ : H.edgeSet}
    (hσ : σ v = e₀) (he₀ : v ∈ (e₀ : Sym2 W))
    (hunique : ∀ e : H.edgeSet, v ∈ (e : Sym2 W) → e = e₀) (j : {x : W // x ≠ v}) :
    induceComplSingletonEdgeEmbedding H v
        (leafTailEdgeEquiv H σ hσ he₀ hunique j) = σ j.1 := by
  classical
  -- Unfold the tail equivalence once, then use the explicit right inverse for induced edges.
  unfold leafTailEdgeEquiv
  simp [induceComplSingletonEdgeEquivAvoidingVertex,
    induceComplSingletonEdgeEmbedding_ambientEdgeAvoidingVertexToInducedEdge]

/-- After moving the unique leaf edge to the distinguished column, the
incidence relation on the deleted-vertex block matches the induced complement graph. -/
lemma leafTailBlock_incidenceSet_iff {W : Type*} (H : SimpleGraph W)
    [DecidableEq W] [DecidableRel H.Adj] (σ : W ≃ H.edgeSet) {v : W} {e₀ : H.edgeSet}
    (hσ : σ v = e₀) (he₀ : v ∈ (e₀ : Sym2 W))
    (hunique : ∀ e : H.edgeSet, v ∈ (e : Sym2 W) → e = e₀)
    (i j : {x : W // x ≠ v}) :
    ((σ j.1 : H.edgeSet) : Sym2 W) ∈ H.incidenceSet i.1 ↔
      ((leafTailEdgeEquiv H σ hσ he₀ hunique j).1 : Sym2 {x : W // x ≠ v}) ∈
        (H.induce ({v}ᶜ : Set W)).incidenceSet i := by
  let e := leafTailEdgeEquiv H σ hσ he₀ hunique j
  have hleft : ((σ j.1 : H.edgeSet) : Sym2 W) ∈ H.incidenceSet i.1 ↔
      i.1 ∈ ((σ j.1 : H.edgeSet) : Sym2 W) := and_iff_right (σ j.1).property
  have hright : (e.1 : Sym2 {x : W // x ≠ v}) ∈
      (H.induce ({v}ᶜ : Set W)).incidenceSet i ↔ i ∈ (e.1 : Sym2 {x : W // x ≠ v}) :=
    and_iff_right e.property
  refine hleft.trans (Iff.trans ?_ hright.symm)
  rw [← induceComplSingletonEdgeEmbedding_leafTailEdgeEquiv
    (H := H) (σ := σ) hσ he₀ hunique j]
  let i' : ↥({v}ᶜ : Set W) := i
  change (i' : W) ∈ Sym2.map (Subtype.val : ↥({v}ᶜ : Set W) → W) e.1 ↔ i' ∈ e.1
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨w, hw, hwEq⟩
    have hwi : w = i' := Subtype.ext hwEq
    exact hwi ▸ hw
  · intro hi
    exact ⟨i', hi, rfl⟩

/-- The deleted-vertex square block of the special-column incidence
matrix is exactly the incidence matrix of the deleted-leaf graph. -/
private lemma leafTailBlock_eq_deleteLeafIncidence {W : Type*} (H : SimpleGraph W)
    [DecidableEq W] [DecidableRel H.Adj] (σ : W ≃ H.edgeSet) {v : W} {e₀ : H.edgeSet}
    (hσ : σ v = e₀) (he₀ : v ∈ (e₀ : Sym2 W))
    (hunique : ∀ e : H.edgeSet, v ∈ (e : Sym2 W) → e = e₀) :
    Matrix.toSquareBlockProp ((H.edgeIncMatrix ℤ).submatrix id σ) (fun x => x ≠ v) =
      (((H.induce ({v}ᶜ : Set W)).edgeIncMatrix ℤ).submatrix id
        (leafTailEdgeEquiv H σ hσ he₀ hunique)) := by
  ext i j
  change H.incMatrix ℤ i.1 (σ j.1) =
    (H.induce ({v}ᶜ : Set W)).incMatrix ℤ i (leafTailEdgeEquiv H σ hσ he₀ hunique j)
  by_cases hinc : ((σ j.1 : H.edgeSet) : Sym2 W) ∈ H.incidenceSet i.1
  · have hinc' :=
      (leafTailBlock_incidenceSet_iff (H := H) (σ := σ) hσ he₀ hunique i j).1 hinc
    -- On an incident edge, both incidence entries are `1`.
    rw [H.incMatrix_of_mem_incidenceSet (R := ℤ) hinc,
      (H.induce ({v}ᶜ : Set W)).incMatrix_of_mem_incidenceSet (R := ℤ) hinc']
  · have hinc' :
        ((leafTailEdgeEquiv H σ hσ he₀ hunique j).1 : Sym2 {x : W // x ≠ v}) ∉
          (H.induce ({v}ᶜ : Set W)).incidenceSet i := by
      intro hinc'
      exact hinc <|
        (leafTailBlock_incidenceSet_iff (H := H) (σ := σ) hσ he₀ hunique i j).2 hinc'
    -- Off the incidence set, both entries vanish.
    rw [H.incMatrix_of_notMem_incidenceSet (R := ℤ) hinc,
      (H.induce ({v}ᶜ : Set W)).incMatrix_of_notMem_incidenceSet (R := ℤ) hinc']

/-- Once the unique leaf edge occupies the distinguished column, the
determinant reduces to the determinant of the deleted-leaf incidence matrix. -/
lemma det_edgeIncMatrix_eq_deleteLeaf_of_aligned_column {W : Type*} (H : SimpleGraph W)
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj] (σ : W ≃ H.edgeSet) {v : W}
    {e₀ : H.edgeSet}
    (hσ : σ v = e₀) (he₀ : v ∈ (e₀ : Sym2 W))
    (hunique : ∀ e : H.edgeSet, v ∈ (e : Sym2 W) → e = e₀) :
    (((H.edgeIncMatrix ℤ).submatrix id σ).det) =
      ((((H.induce ({v}ᶜ : Set W)).edgeIncMatrix ℤ).submatrix id
          (leafTailEdgeEquiv H σ hσ he₀ hunique)).det) := by
  let M : Matrix W W ℤ := ((H.edgeIncMatrix ℤ).submatrix id σ)
  have he₀_inc : (e₀ : Sym2 W) ∈ H.incidenceSet v := by
    simpa using (SimpleGraph.edge_mem_incidenceSet_iff (G := H) (a := v) (e := e₀)).2 he₀
  have htop :
      (Matrix.toSquareBlockProp M (fun x => x = v)).det = 1 := by
    have hdet :=
      Matrix.det_eq_elem_of_subsingleton
        (Matrix.toSquareBlockProp M (fun x => x = v)) ⟨v, rfl⟩
    rw [hdet]
    -- The singleton block records the unique `1` on the leaf row and special leaf column.
    simpa [M, Matrix.toSquareBlockProp_def, Matrix.submatrix_apply, SimpleGraph.edgeIncMatrix, hσ]
      using H.incMatrix_of_mem_incidenceSet (R := ℤ) he₀_inc
  have hupper :
      ∀ i : W, i = v → ∀ j : W, j ≠ v → M i j = 0 := by
    intro i hi j hj
    subst i
    -- Every non-special column avoids the leaf vertex, so the leaf row vanishes there.
    rw [show M v j = H.incMatrix ℤ v (σ j) by
      simp [M, SimpleGraph.edgeIncMatrix, Matrix.submatrix_apply]]
    refine H.incMatrix_of_notMem_incidenceSet (R := ℤ) ?_
    intro hmem
    have hv : v ∈ ((σ j : H.edgeSet) : Sym2 W) :=
      (SimpleGraph.edge_mem_incidenceSet_iff (G := H) (a := v) (e := σ j)).1 hmem
    have hσj : σ j = e₀ := hunique (σ j) hv
    exact hj (σ.injective (by simpa [hσ] using hσj))
  -- The special-column matrix is upper block triangular with singleton `1` block.
  calc
    M.det =
        (Matrix.toSquareBlockProp M (fun x => x = v)).det *
          (Matrix.toSquareBlockProp M (fun x => x ≠ v)).det := by
            simpa [M] using Matrix.twoBlockTriangular_det' M (fun x => x = v) hupper
    _ =
        (((H.induce ({v}ᶜ : Set W)).edgeIncMatrix ℤ).submatrix id
          (leafTailEdgeEquiv H σ hσ he₀ hunique)).det := by
            rw [htop, one_mul, leafTailBlock_eq_deleteLeafIncidence
              (H := H) (σ := σ) hσ he₀ hunique]
            rfl

/-- For a connected non-bipartite graph with equally many vertices and edges, the full integer
edge-incidence matrix has absolute determinant `2` under any vertex-to-edge indexing. -/
theorem edgeIncMatrix_abs_det_eq_two_of_odd_unicyclic {W : Type u} (H : SimpleGraph W)
    [Finite W] [Fintype W] [DecidableEq W] [DecidableRel H.Adj] (hconn : H.Connected)
    (hcard : Nat.card H.edgeSet = Nat.card W) (hnon : ¬ H.IsBipartite)
    (σ : W ≃ H.edgeSet) :
    |(((H.edgeIncMatrix ℤ).submatrix id σ).det)| = 2 := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∀ {W : Type u} (H : SimpleGraph W), [Finite W] → [Fintype W] → [DecidableEq W] →
      [DecidableRel H.Adj] → H.Connected → Nat.card H.edgeSet = Nat.card W →
      ¬ H.IsBipartite → (σ : W ≃ H.edgeSet) → Nat.card W = n →
      |(((H.edgeIncMatrix ℤ).submatrix id σ).det)| = 2
  have hmain : ∀ n : ℕ, P n := by
    intro n
    induction n with
    | zero =>
        intro W H _ _ _ _ hconn hcard hnon σ hW
        have hpos : 0 < Nat.card W := Nat.card_pos_iff.mpr ⟨hconn.nonempty, inferInstance⟩
        exact False.elim ((Nat.ne_of_gt hpos) hW)
    | succ n ih =>
        intro W H _ _ _ _ hconn hcard hnon σ hW
        rcases isCycles_or_exists_leaf_of_connected_card_eq
            (H := H) hconn hcard hnon with hcyc | ⟨v, hleaf⟩
        · rcases
            exists_spanning_cycle_of_connected_isCycles (H := H) hconn hnon hcyc
              with ⟨v, p, hpCycle, hpSpan⟩
          have hpHam : p.IsHamiltonianCycle :=
            isHamiltonianCycle_of_spanning_eq (H := H) hconn hnon hpCycle hpSpan
          have hcycle : H ≃g cycleGraph p.length :=
            hamiltonianCycleSpanningIsoCycleGraph (H := H) hpHam hpSpan
          have hlength := cycle_spanning_eq_length_eq_card H hconn hnon hpCycle hpSpan
          have hcardGe : 3 ≤ Fintype.card W := hlength ▸ hpCycle.three_le_length
          have hlengthGe : 3 ≤ p.length := hlength.symm ▸ hcardGe
          have hodd : Odd p.length := by
            by_contra hEven
            have hbiCycle : (cycleGraph p.length).IsBipartite :=
              (SimpleGraph.cycleGraph.bicoloring_of_even p.length
                (Nat.not_odd_iff_even.mp hEven)).colorable
            exact hnon ⟨Classical.choice hbiCycle |>.comp hcycle.toHom⟩
          simpa using
            (edgeIncMatrix_abs_det_eq_two_of_odd_cycle (G := H) σ hcycle
              hlengthGe hodd)
        · let H' : SimpleGraph ↥({v}ᶜ : Set W) := H.induce ({v}ᶜ : Set W)
          have hpack :
              H'.Connected ∧ Nat.card H'.edgeSet = Nat.card ↥({v}ᶜ : Set W) :=
            connected_card_eq_deleteLeaf (H := H) hconn hcard hleaf
          have hconn' : H'.Connected := hpack.1
          have hcard' : Nat.card H'.edgeSet = Nat.card ↥({v}ᶜ : Set W) := hpack.2
          have hnon' : ¬ H'.IsBipartite :=
            induceComplSingleton_not_isBipartite_of_leaf (H := H) hleaf hnon
          obtain ⟨u, huv, hu_unique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hleaf
          let e₀ : H.edgeSet := ⟨s(v, u), H.mem_edgeSet.mpr huv⟩
          have he₀_mem : v ∈ (e₀ : Sym2 W) := by
            simp [e₀]
          have hleaf_edge_unique : ∀ e : H.edgeSet, v ∈ (e : Sym2 W) → e = e₀ := by
            intro e hv
            rcases Sym2.mem_iff_exists.mp hv with ⟨w, hw⟩
            have hvw : H.Adj v w := by
              exact H.mem_edgeSet.mp (by simpa [hw] using e.2)
            have hwu : w = u := hu_unique w hvw
            apply Subtype.ext
            simpa [e₀, hw, hwu]
          let σ₀ : W ≃ H.edgeSet := (Equiv.swap v (σ.symm e₀)).trans σ
          have hσ₀ : σ₀ v = e₀ := by
            simp [σ₀]
          have hσ_swap :
              |(((H.edgeIncMatrix ℤ).submatrix id σ₀).det)| =
                |(((H.edgeIncMatrix ℤ).submatrix id σ).det)| := by
            -- Reindex the columns by a single swap so the leaf edge lands in the `v`-column.
            simpa [σ₀, Matrix.submatrix_submatrix, Function.comp_def] using
              Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl W)
                (Equiv.swap v (σ.symm e₀)) ((H.edgeIncMatrix ℤ).submatrix id σ)
          have hW' : Nat.card ↥({v}ᶜ : Set W) = n := by
            have hverts' : Nat.card ↥({v}ᶜ : Set W) = Nat.card W - 1 := by
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_compl_set]
              simp
            omega
          have hdet_delete :
              |(((H.edgeIncMatrix ℤ).submatrix id σ₀).det)| = 2 := by
            -- Reduce the determinant to the deleted graph and invoke the induction hypothesis.
            rw [det_edgeIncMatrix_eq_deleteLeaf_of_aligned_column
              (H := H) (σ := σ₀) hσ₀ he₀_mem hleaf_edge_unique]
            exact ih (W := ↥({v}ᶜ : Set W)) H' hconn' hcard' hnon'
              (leafTailEdgeEquiv H σ₀ hσ₀ he₀_mem hleaf_edge_unique) hW'

          exact hσ_swap.symm.trans hdet_delete
  exact hmain (Nat.card W) H hconn hcard hnon σ rfl

/-- For a connected non-bipartite graph with equally many vertices and edges, the full integer
edge-incidence matrix has determinant `2` or `-2` under any vertex-to-edge indexing. -/
theorem edgeIncMatrix_det_eq_two_or_neg_two_of_odd_unicyclic {W : Type*} (H : SimpleGraph W)
    [Finite W] [Fintype W] [DecidableEq W] [DecidableRel H.Adj] (hconn : H.Connected)
    (hcard : Nat.card H.edgeSet = Nat.card W) (hnon : ¬ H.IsBipartite)
    (σ : W ≃ H.edgeSet) :
    (((H.edgeIncMatrix ℤ).submatrix id σ).det = 2) ∨
      (((H.edgeIncMatrix ℤ).submatrix id σ).det = -2) := by

  apply eq_or_eq_neg_of_abs_eq
  simpa using edgeIncMatrix_abs_det_eq_two_of_odd_unicyclic H hconn hcard hnon σ

end SimpleGraph
