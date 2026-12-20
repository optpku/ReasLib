/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.GridGraph
public import ReasLib.LinearAlgebra.Matrix.PathDifference
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The path-graph Neumann Laplacian

The real Laplacian of a finite path acts by one-sided differences at the
endpoints and by the negative centered second difference at interior vertices.
The Neumann Laplacian on a path factors as the path difference matrix times its
transpose. After scaling by the number of vertices, it is positive semidefinite
and its kernel consists exactly of the constant vectors.
-/

public section

namespace SimpleGraph

/-- The path-graph Laplacian at the left endpoint is the
expected one-sided second difference. -/
theorem pathGraph_lapMatrix_mulVec_apply_zero (n : ℕ) (x : Fin (n + 2) → ℝ) :
    Matrix.mulVec ((SimpleGraph.pathGraph (n + 2)).lapMatrix ℝ) x 0 = x 0 - x 1 := by
  -- First identify the unique neighbor of `0`, then apply the graph-Laplacian action formula.
  have hneighborSet :
      (SimpleGraph.pathGraph (n + 2)).neighborSet 0 = ({1} : Set (Fin (n + 2))) := by
    ext u
    simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, SimpleGraph.pathGraph_adj,
      Fin.ext_iff]
    constructor
    · intro hu
      rcases hu with hu | hu
      · simpa using hu.symm
      · exact (Nat.succ_ne_zero _ hu).elim
    · intro hu
      left
      simpa using hu.symm
  have hneighbor :
      (SimpleGraph.pathGraph (n + 2)).neighborFinset 0 = {1} := by
    ext u
    have hu : u ∈ (SimpleGraph.pathGraph (n + 2)).neighborSet 0 ↔ u ∈ ({1} : Set (Fin (n + 2))) := by
      rw [hneighborSet]
    simpa [SimpleGraph.mem_neighborSet] using hu
  have hdegree : (SimpleGraph.pathGraph (n + 2)).degree 0 = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hneighbor]
    simp
  -- With the endpoint degree and neighbor set fixed, the scalar formula is immediate.
  rw [SimpleGraph.lapMatrix_mulVec_apply, hdegree, hneighbor]
  simp

/-- The path-graph Laplacian at an interior vertex is the
standard centered second difference. -/
theorem pathGraph_lapMatrix_mulVec_apply_succ (n : ℕ) (x : Fin (n + 2) → ℝ) (j : Fin n) :
    Matrix.mulVec ((SimpleGraph.pathGraph (n + 2)).lapMatrix ℝ) x ((Fin.castSucc j).succ) =
      2 * x ((Fin.castSucc j).succ) - x (Fin.castSucc (Fin.castSucc j)) - x j.succ.succ := by
  -- First normalize the two neighbors of the interior vertex as its predecessor and successor.
  have hneighbor :
      (SimpleGraph.pathGraph (n + 2)).neighborFinset ((Fin.castSucc j).succ) =
        {Fin.castSucc (Fin.castSucc j), j.succ.succ} := by
    have hneighborSet :
        (SimpleGraph.pathGraph (n + 2)).neighborSet ((Fin.castSucc j).succ) =
          ({Fin.castSucc (Fin.castSucc j), j.succ.succ} : Set (Fin (n + 2))) := by
      ext u
      simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff,
        SimpleGraph.pathGraph_adj, Fin.ext_iff]
      constructor
      · intro hu
        rcases hu with hu | hu
        · right
          simp [Fin.val_succ, Fin.val_castSucc] at hu ⊢
          omega
        · left
          simp [Fin.val_succ, Fin.val_castSucc] at hu ⊢
          omega
      · intro hu
        rcases hu with hu | hu
        · right
          simp [Fin.val_succ, Fin.val_castSucc] at hu ⊢
          omega
        · left
          simp [Fin.val_succ, Fin.val_castSucc] at hu ⊢
          omega
    ext u
    have hu :
        u ∈ (SimpleGraph.pathGraph (n + 2)).neighborSet ((Fin.castSucc j).succ) ↔
          u ∈ ({Fin.castSucc (Fin.castSucc j), j.succ.succ} : Set (Fin (n + 2))) := by
      rw [hneighborSet]
    simpa [SimpleGraph.mem_neighborSet] using hu
  have hne : Fin.castSucc (Fin.castSucc j) ≠ j.succ.succ := by
    intro h
    have hval := congrArg Fin.val h
    simp [Fin.val_succ, Fin.val_castSucc] at hval
    omega
  have hdegree : (SimpleGraph.pathGraph (n + 2)).degree ((Fin.castSucc j).succ) = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hneighbor]
    simp [hne]
  -- Once the graph side is in endpoint/interior normal form, the centered difference is explicit.
  rw [SimpleGraph.lapMatrix_mulVec_apply, hdegree, hneighbor]
  rw [Finset.sum_pair hne]
  ring

/-- The path-graph Laplacian at the right endpoint is the
expected one-sided second difference. -/
theorem pathGraph_lapMatrix_mulVec_apply_last (n : ℕ) (x : Fin (n + 2) → ℝ) :
    Matrix.mulVec ((SimpleGraph.pathGraph (n + 2)).lapMatrix ℝ) x (Fin.last (n + 1)) =
      x (Fin.last (n + 1)) - x (Fin.castSucc (Fin.last n)) := by
  -- First identify the unique neighbor of the terminal vertex, then evaluate the Laplacian.
  have hneighborSet :
      (SimpleGraph.pathGraph (n + 2)).neighborSet (Fin.last (n + 1)) =
        ({Fin.castSucc (Fin.last n)} : Set (Fin (n + 2))) := by
    ext u
    simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, SimpleGraph.pathGraph_adj,
      Fin.ext_iff]
    constructor
    · intro hu
      rcases hu with hu | hu
      · have : False := by
          have hu' : n + 2 = u.1 := by
            simp [Fin.val_last] at hu ⊢
            exact hu
          exact (Nat.ne_of_lt u.is_lt hu'.symm).elim
        exact this.elim
      · simp [Fin.val_last] at hu ⊢
        omega
    · intro hu
      right
      simp [Fin.val_last] at hu ⊢
      omega
  have hneighbor :
      (SimpleGraph.pathGraph (n + 2)).neighborFinset (Fin.last (n + 1)) =
        {Fin.castSucc (Fin.last n)} := by
    ext u
    have hu :
        u ∈ (SimpleGraph.pathGraph (n + 2)).neighborSet (Fin.last (n + 1)) ↔
          u ∈ ({Fin.castSucc (Fin.last n)} : Set (Fin (n + 2))) := by
      rw [hneighborSet]
    simpa [SimpleGraph.mem_neighborSet] using hu
  have hdegree : (SimpleGraph.pathGraph (n + 2)).degree (Fin.last (n + 1)) = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hneighbor]
    simp
  -- With the terminal degree and neighbor set fixed, the endpoint formula is immediate.
  rw [SimpleGraph.lapMatrix_mulVec_apply, hdegree, hneighbor]
  simp

end SimpleGraph

namespace Matrix

/-- The discrete Neumann Laplacian on the conductivity grid, realized as the path-graph
Laplacian on `Fin (n + 1)`. -/
@[expose] noncomputable def pathNeumannLaplacian (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (SimpleGraph.pathGraph (n + 1)).lapMatrix ℝ

/-- The discrete Neumann Laplacian agrees with the path-graph Laplacian. -/
theorem pathNeumannLaplacian_eq_lapMatrix (n : ℕ) :
    pathNeumannLaplacian n = (SimpleGraph.pathGraph (n + 1)).lapMatrix ℝ := by
  -- This theorem just unfolds the definition of `pathNeumannLaplacian`.
  rfl

/-- The discrete Neumann Laplacian is the unweighted Gram operator of `pathDifference`. -/
theorem pathNeumannLaplacian_eq_pathDifference_mul_transpose (n : ℕ) :
    pathNeumannLaplacian n =
      pathDifference n * Matrix.transpose (pathDifference n) := by
  cases n with
  | zero =>
      -- In the `1 × 1` base case, both matrices are visibly zero.
      ext i j
      fin_cases i
      fin_cases j
      simp [pathNeumannLaplacian_eq_lapMatrix, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix]
  | succ n =>
      -- Compare the two matrix actions at each row of the path.
      rw [Matrix.ext_iff_mulVec]
      intro x
      funext i
      refine Fin.cases ?_ ?_ i
      · -- The left endpoint matches the top row of the discrete Gram operator.
        calc
          Matrix.mulVec (pathNeumannLaplacian (n + 1)) x 0 = x 0 - x 1 := by
            rw [pathNeumannLaplacian_eq_lapMatrix, SimpleGraph.pathGraph_lapMatrix_mulVec_apply_zero]
          _ =
              Matrix.mulVec
                (pathDifference (n + 1) * Matrix.transpose (pathDifference (n + 1))) x 0 := by
            rw [← Matrix.mulVec_mulVec]
            simpa [pathDifference_transpose_mulVec_apply] using
              (pathDifference_mulVec_apply_zero n
                ((Matrix.transpose (pathDifference (n + 1))).mulVec x)).symm
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · -- The right endpoint matches the last row after expanding the terminal difference.
          calc
            Matrix.mulVec (pathNeumannLaplacian (n + 1)) x (Fin.last n).succ =
                x (Fin.last (n + 1)) - x (Fin.castSucc (Fin.last n)) := by
              rw [pathNeumannLaplacian_eq_lapMatrix]
              simpa using SimpleGraph.pathGraph_lapMatrix_mulVec_apply_last n x
          _ =
                Matrix.mulVec
                  (pathDifference (n + 1) * Matrix.transpose (pathDifference (n + 1))) x
                  (Fin.last n).succ := by
              rw [← Matrix.mulVec_mulVec]
              simpa [pathDifference_transpose_mulVec_apply] using
                (pathDifference_mulVec_apply_last n
                  ((Matrix.transpose (pathDifference (n + 1))).mulVec x)).symm
        · intro j
          -- Every interior row becomes the centered second difference on both sides.
          have hGram :
              Matrix.mulVec
                  (pathDifference (n + 1) * Matrix.transpose (pathDifference (n + 1))) x
                  (Fin.castSucc j).succ =
                (x ((Fin.castSucc j).succ) - x j.succ.succ) -
                  (x (Fin.castSucc (Fin.castSucc j)) - x ((Fin.castSucc j).succ)) := by
            rw [← Matrix.mulVec_mulVec]
            simpa [pathDifference_transpose_mulVec_apply, ← Fin.castSucc_succ] using
              pathDifference_mulVec_apply_succ n
                ((Matrix.transpose (pathDifference (n + 1))).mulVec x) j
          calc
            Matrix.mulVec (pathNeumannLaplacian (n + 1)) x (Fin.castSucc j).succ =
                2 * x ((Fin.castSucc j).succ) - x (Fin.castSucc (Fin.castSucc j)) -
                  x j.succ.succ := by
              rw [pathNeumannLaplacian_eq_lapMatrix, SimpleGraph.pathGraph_lapMatrix_mulVec_apply_succ]
            _ = (x ((Fin.castSucc j).succ) - x j.succ.succ) -
                  (x (Fin.castSucc (Fin.castSucc j)) - x ((Fin.castSucc j).succ)) := by
              ring
            _ =
                Matrix.mulVec
                  (pathDifference (n + 1) * Matrix.transpose (pathDifference (n + 1))) x
                  (Fin.castSucc j).succ := by
              exact hGram.symm

/-- At inverse mesh width `n + 1`, the scaled discrete Neumann Laplacian equals
the path difference Gram matrix scaled by the same factor. -/
theorem pathNeumannLaplacian_smul_eq_pathDifference_mul_transpose (n : ℕ) :
    (n + 1 : ℝ) • pathNeumannLaplacian n =
      (n + 1 : ℝ) • (pathDifference n * Matrix.transpose (pathDifference n)) :=
  congrArg ((n + 1 : ℝ) • ·) (pathNeumannLaplacian_eq_pathDifference_mul_transpose n)

/-- The discrete Neumann Laplacian scaled by the inverse mesh width `n + 1` is
positive semidefinite. -/
theorem pathNeumannLaplacian_smul_posSemidef (n : ℕ) :
    Matrix.PosSemidef ((n + 1 : ℝ) • pathNeumannLaplacian n) := by
  rw [pathNeumannLaplacian_eq_lapMatrix]
  exact (SimpleGraph.posSemidef_lapMatrix ℝ (SimpleGraph.pathGraph (n + 1))).smul
    (add_nonneg n.cast_nonneg zero_le_one)

/-- A real vector on the path with `n + 1` vertices lies in the kernel of the discrete
Neumann Laplacian scaled by the inverse mesh width `n + 1` exactly when it is constant. -/
theorem pathNeumannLaplacian_smul_mulVec_eq_zero_iff_exists_const (n : ℕ)
    (x : Fin (n + 1) → ℝ) :
    Matrix.mulVec ((n + 1 : ℝ) • pathNeumannLaplacian n) x = 0 ↔
      ∃ c : ℝ, x = fun _ ↦ c := by
  rw [pathNeumannLaplacian_eq_lapMatrix, Matrix.smul_mulVec]
  constructor
  · intro hx
    have hscale : (n + 1 : ℝ) ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos n.cast_nonneg zero_lt_one)
    have hxPath : Matrix.mulVec ((SimpleGraph.pathGraph (n + 1)).lapMatrix ℝ) x = 0 :=
      (smul_eq_zero.mp hx).resolve_left hscale
    have hpath :=
      ((SimpleGraph.pathGraph (n + 1)).lapMatrix_mulVec_eq_zero_iff_forall_reachable).mp hxPath
    exact ⟨x 0, funext fun i ↦ hpath i 0 ((SimpleGraph.connected_pathGraph_add_one n).preconnected i 0)⟩
  · rintro ⟨c, rfl⟩
    have hconst :
        Matrix.mulVec ((SimpleGraph.pathGraph (n + 1)).lapMatrix ℝ) (fun _ ↦ c) = 0 :=
      ((SimpleGraph.pathGraph (n + 1)).lapMatrix_mulVec_eq_zero_iff_forall_reachable).mpr
        (fun _ _ _ ↦ rfl)
    rw [hconst, smul_zero]

end Matrix
