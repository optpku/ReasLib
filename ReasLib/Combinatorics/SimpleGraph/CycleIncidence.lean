/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.CycleGraph
public import ReasLib.Combinatorics.SimpleGraph.Incidence
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Incidence matrices of cycle graphs

The standard square integer matrix has a column for each cyclic index,
with ones at that index and its successor. For size `n ≥ 2`, expansion
along the first row gives determinant `1 + (-1)^(n - 1)`.

For a cycle graph with at least three vertices, reindexing its edge
incidence matrix preserves the absolute determinant. The determinant
therefore has absolute value two for an odd cycle and is zero for an
even cycle.
-/

public section

namespace Matrix

variable {n : ℕ}

/-- Rotating a non-last index sends `i.castSucc` to `i.succ`. -/
private lemma finRotate_castSucc (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

/-- The square integer incidence matrix with columns indexed by consecutive edges. An entry is
`1` when its row is the column index or its cyclic successor, and `0` otherwise. -/
@[expose] def cycleIncidence (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ if i = j ∨ i = finRotate n j then 1 else 0

/-- In the standard cycle matrix, the first row is supported only in the
first and last columns. -/
private lemma cycleIncidence_firstRow_eq_zero {m : ℕ} {j : Fin (m + 2)}
    (hj0 : j ≠ 0) (hjlast : j ≠ Fin.last (m + 1)) :
    cycleIncidence (m + 2) 0 j = 0 := by
  -- Away from the two endpoint columns, neither defining disjunct for a `1` entry can occur.
  rw [cycleIncidence]
  apply ite_eq_right
  rintro (hdiag | hrotate)
  · exact hj0 hdiag.symm
  · have hval : (0 : ℕ) = (finRotate (m + 2) j : ℕ) := congrArg Fin.val hrotate
    rw [coe_finRotate] at hval
    simp [hjlast] at hval

/-- Above the diagonal, the first Laplace minor has zero entries. -/
private lemma cycleIncidence_minorFirst_eq_zero_of_lt
    {n : ℕ} {i j : Fin n} (hij : i < j) :
    ((cycleIncidence (n + 1)).submatrix Fin.succ Fin.succ) i j = 0 := by
  -- Above the diagonal, the lower minor misses both the diagonal and rotated branches.
  rw [Matrix.submatrix_apply, cycleIncidence]
  apply ite_eq_right
  rintro (hdiag | hrotate)
  · exact hij.ne ((Fin.succ_injective _) hdiag)
  · have hval : (i.succ : ℕ) = (finRotate (n + 1) j.succ : ℕ) := congrArg Fin.val hrotate
    rw [coe_finRotate] at hval
    by_cases hjlast : j.succ = Fin.last n
    · simp [hjlast] at hval
    · simp [hjlast, Fin.val_succ] at hval
      omega

/-- Below the diagonal, the second Laplace minor has zero entries. -/
private lemma cycleIncidence_minorLast_eq_zero_of_lt
    {n : ℕ} {i j : Fin n} (hij : j < i) :
    ((cycleIncidence (n + 1)).submatrix Fin.succ Fin.castSucc) i j = 0 := by
  -- Rotation sends the column index to its successor.
  rw [Matrix.submatrix_apply, cycleIncidence, finRotate_castSucc]
  apply ite_eq_right
  rintro (hdiag | hrotate)
  · have hval : i.val + 1 = j.val := by
      simpa using congrArg Fin.val hdiag
    omega
  · exact hij.ne (((Fin.succ_injective _) hrotate).symm)

/-- Removing the first row and first column from the standard cycle
matrix leaves a lower triangular matrix with diagonal entries `1`. -/
private lemma cycleIncidence_minorFirst_lowerTriangular (n : ℕ) :
    ((cycleIncidence (n + 1)).submatrix Fin.succ Fin.succ).BlockTriangular OrderDual.toDual := by
  intro i j hij
  exact cycleIncidence_minorFirst_eq_zero_of_lt (i := i) (j := j) hij

/-- Removing the first row and last column from the standard cycle
matrix leaves an upper triangular matrix with diagonal entries `1`. -/
private lemma cycleIncidence_minorLast_upperTriangular (n : ℕ) :
    ((cycleIncidence (n + 1)).submatrix Fin.succ Fin.castSucc).BlockTriangular id := by
  -- The second Laplace minor is upper triangular because its below-diagonal entries all vanish.
  intro i j hij
  exact cycleIncidence_minorLast_eq_zero_of_lt (n := n) hij

/-- Both Laplace-expansion minors of the standard cycle matrix have
determinant `1`. -/
private lemma cycleIncidence_minor_dets (n : ℕ) :
    ((cycleIncidence (n + 1)).submatrix Fin.succ Fin.succ).det = 1 ∧
      ((cycleIncidence (n + 1)).submatrix Fin.succ Fin.castSucc).det = 1 := by
  constructor
  · -- The first minor is lower triangular, so its determinant is the product of diagonal ones.
    rw [Matrix.det_of_isLowerTriangular _ (cycleIncidence_minorFirst_lowerTriangular n)]
    apply Fintype.prod_eq_one
    intro i
    simp [Matrix.submatrix_apply, cycleIncidence]
  · -- The second minor is upper triangular, and its diagonal ones come from the rotated branch.
    rw [Matrix.det_of_isUpperTriangular (cycleIncidence_minorLast_upperTriangular n)]
    apply Fintype.prod_eq_one
    intro i
    simp [Matrix.submatrix_apply, cycleIncidence]

/-- For `n ≥ 2`, the square cycle-incidence matrix has determinant `1 + (-1)^(n - 1)`. -/
lemma det_cycleIncidence (n : ℕ) (htwo : 2 ≤ n) :
    (cycleIncidence n).det = 1 + (-1 : ℤ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le htwo
  have hmain : (cycleIncidence (m + 2)).det = 1 + (-1 : ℤ) ^ (m + 1) := by
    have h00 : cycleIncidence (m + 2) 0 0 = 1 := by
      -- The `(0,0)` entry is on the diagonal.
      simp [cycleIncidence]
    have h0last : cycleIncidence (m + 2) 0 (Fin.last (m + 1)) = 1 := by
      -- The top-right corner is the wrap-around edge of the cycle.
      simp [cycleIncidence]
    have hminor_zero :
        (((cycleIncidence (m + 2)).submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det) = 1 := by
      -- Deleting row `0` and column `0` gives the lower-triangular minor.
      simpa using (cycleIncidence_minor_dets (n := m + 1)).1
    have hminor_last :
        (((cycleIncidence (m + 2)).submatrix Fin.succ (Fin.last (m + 1)).succAbove).det) = 1 := by
      -- Deleting row `0` and the last column gives the upper-triangular minor.
      simpa using (cycleIncidence_minor_dets (n := m + 1)).2
    have hlastsucc : (Fin.last m).succ = Fin.last (m + 1) := by
      simp [Fin.succ_last]
    have h0tail : cycleIncidence (m + 2) 0 (Fin.last m).succ = 1 := by
      simpa [hlastsucc] using h0last
    have hminor_tail :
        (((cycleIncidence (m + 2)).submatrix Fin.succ (Fin.last m).succ.succAbove).det) = 1 := by
      simpa [hlastsucc] using hminor_last
    have htail :
        ∑ i : Fin (m + 1),
            (-1 : ℤ) ^ ((i.succ : Fin (m + 2)) : ℕ) * cycleIncidence (m + 2) 0 i.succ *
              (((cycleIncidence (m + 2)).submatrix Fin.succ i.succ.succAbove).det) =
          (-1 : ℤ) ^ (((Fin.last m).succ : Fin (m + 2)) : ℕ) *
            cycleIncidence (m + 2) 0 (Fin.last m).succ *
              (((cycleIncidence (m + 2)).submatrix Fin.succ (Fin.last m).succ.succAbove).det) := by
      -- Every summand except the last one vanishes because the first row has no interior support.
      refine Finset.sum_eq_single (Fin.last m) ?_ ?_
      · rintro i - hi
        have hi_last : i.succ ≠ Fin.last (m + 1) := by
          simpa using (Fin.succ_ne_last_iff i).2 hi
        have hrow :
            cycleIncidence (m + 2) 0 i.succ = 0 :=
          cycleIncidence_firstRow_eq_zero (j := i.succ) (by simp) hi_last
        simp [hrow]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_univ _)
    -- Expand along the first row, then collapse to the two endpoint minors.
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, htail, h00, hminor_zero, h0tail, hminor_tail]
    simp [Fin.succ_last]
  have hm2 : m + 2 = 2 + m := by omega
  calc
    (cycleIncidence (2 + m)).det = (cycleIncidence (m + 2)).det := by
      exact congrArg (fun k ↦ (cycleIncidence k).det) hm2.symm
    _ = 1 + (-1 : ℤ) ^ (m + 1) := hmain
    _ = 1 + (-1 : ℤ) ^ (2 + m - 1) := by
          rw [show m + 1 = 2 + m - 1 by omega]

end Matrix

namespace SimpleGraph

open Matrix

variable {n : ℕ}

/-- Under the canonical edge ordering, the cycle incidence matrix is the
standard band matrix with ones on the diagonal and subdiagonal, with the wrap-around entry in the
top-right corner. -/
lemma edgeIncMatrix_cycleGraph_eq (hcycle_len : 3 ≤ n) :
    ((cycleGraph n).edgeIncMatrix ℤ).submatrix id (cycleGraphEdgeEquiv (n := n) hcycle_len) =
      Matrix.cycleIncidence n := by
  ext i j
  -- Under the consecutive edge ordering, each column is the incidence indicator of `{j, j + 1}`.
  rw [SimpleGraph.edgeIncMatrix, Matrix.submatrix_apply, Matrix.submatrix_apply,
    SimpleGraph.incMatrix_apply']
  simp [Matrix.cycleIncidence, cycleGraphEdge_mem_incidenceSet_iff]

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- After transporting a cycle graph along an isomorphism and then
ordering its edges consecutively, the absolute determinant is the one of `Matrix.cycleIncidence`. -/
lemma abs_det_edgeIncMatrix_eq_cycleIncidence
    (σ : V ≃ G.edgeSet) {n : ℕ} (hcycle : G ≃g cycleGraph n) (hcycle_len : 3 ≤ n) :
    |((G.edgeIncMatrix ℤ).submatrix id σ).det| = |(Matrix.cycleIncidence n).det| := by
  let ρ : Fin n ≃ V := hcycle.toEquiv.symm
  let κ : Fin n ≃ V :=
    ((cycleGraphEdgeEquiv (n := n) hcycle_len).trans hcycle.mapEdgeSet.symm).trans σ.symm
  -- Reindex rows by the cycle-graph isomorphism and columns by the consecutive edge ordering.
  have habs :
      |((((G.edgeIncMatrix ℤ).submatrix id σ).submatrix ρ κ).det)| =
        |(((G.edgeIncMatrix ℤ).submatrix id σ).det)| := by
    simpa [ρ, κ] using
      Matrix.abs_det_submatrix_equiv_equiv ρ κ ((G.edgeIncMatrix ℤ).submatrix id σ)
  have hsub :
      (((G.edgeIncMatrix ℤ).submatrix id σ).submatrix ρ κ) =
        (((G.edgeIncMatrix ℤ).submatrix ρ hcycle.mapEdgeSet.symm).submatrix id
          (cycleGraphEdgeEquiv (n := n) hcycle_len)) := by
    ext i j
    simp [ρ, κ, Matrix.submatrix_apply]
  calc
    |((G.edgeIncMatrix ℤ).submatrix id σ).det| =
        |((((G.edgeIncMatrix ℤ).submatrix id σ).submatrix ρ κ).det)| := habs.symm
    _ =
        |((((G.edgeIncMatrix ℤ).submatrix ρ hcycle.mapEdgeSet.symm).submatrix id
            (cycleGraphEdgeEquiv (n := n) hcycle_len)).det)| := by
          rw [hsub]
    _ = |(((cycleGraph n).edgeIncMatrix ℤ).submatrix id
          (cycleGraphEdgeEquiv (n := n) hcycle_len)).det| := by
          rw [edgeIncMatrix_submatrix_iso_eq (G := G) (G' := cycleGraph n) hcycle ℤ]
    _ = |(Matrix.cycleIncidence n).det| := by
          rw [edgeIncMatrix_cycleGraph_eq (n := n) hcycle_len]

/-- If `G` is isomorphic to an odd cycle of length at least three, the
absolute value of the determinant of any square reindexing of its edge-indexed incidence matrix is
`2`. -/
theorem abs_det_edgeIncMatrix_of_odd_cycle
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
        |((G.edgeIncMatrix ℤ).submatrix id σ).det| = |(Matrix.cycleIncidence n).det| := by
            exact abs_det_edgeIncMatrix_eq_cycleIncidence (G := G) σ hcycle hcycle_len
        _ = |1 + (-1 : ℤ) ^ (n - 1)| := by rw [Matrix.det_cycleIncidence (n := n) hnm2]
        _ = 2 := by simp [hEven.neg_one_pow]

/-- If `G` is isomorphic to an even cycle of length at least three, the
determinant of its square reindexed edge-indexed incidence matrix is `0`. -/
theorem det_edgeIncMatrix_of_even_cycle
    (σ : V ≃ G.edgeSet) {n : ℕ} (hcycle : G ≃g cycleGraph n) (hcycle_len : 3 ≤ n)
    (heven : Even n) :
    ((G.edgeIncMatrix ℤ).submatrix id σ).det = 0 := by
  have hnm2 : 2 ≤ n := le_trans (by decide) hcycle_len
  have hOdd : Odd (n - 1) := by
    rcases heven with ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    omega
  have habs :
      |((G.edgeIncMatrix ℤ).submatrix id σ).det| = 0 := by
    -- Transport to the canonical cycle matrix and use the odd exponent to cancel the two terms.
    calc
      |((G.edgeIncMatrix ℤ).submatrix id σ).det| = |(Matrix.cycleIncidence n).det| := by
          exact abs_det_edgeIncMatrix_eq_cycleIncidence (G := G) σ hcycle hcycle_len
      _ = |1 + (-1 : ℤ) ^ (n - 1)| := by rw [Matrix.det_cycleIncidence (n := n) hnm2]
      _ = 0 := by simp [hOdd.neg_one_pow]
  exact abs_eq_zero.mp habs

end SimpleGraph
