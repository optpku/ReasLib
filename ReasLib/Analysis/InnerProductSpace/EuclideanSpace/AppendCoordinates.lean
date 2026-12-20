/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Appending coordinates in Euclidean space

The linear equivalence `prodLinearEquiv_append` sends a real coordinate vector
and a scalar to the vector with that scalar appended as its last coordinate.
The lemmas identify the original coordinates and the last coordinate, and show
that a block can be prepended either before or after appending the scalar.

For coordinate vectors over a semiring, the dot product with a concatenated
vector splits into the sum of the dot products on its two blocks.
-/

public section

/-- Appending a scalar in Euclidean space appends one final coordinate. -/
theorem prodLinearEquiv_append_ofLp {n : ℕ} (x : Fin n → ℝ) (μ : ℝ) :
    (prodLinearEquiv_append (x, μ)).ofLp = Fin.snoc x μ := by
  change prodLinearEquiv_append_coord n (x, μ) = _
  rw [prodLinearEquiv_append_coord_apply]
  exact Fin.append_right_eq_snoc x (fun _ : Fin 1 => μ)

/-- The first coordinates recover the vector before appending a scalar. -/
theorem prodLinearEquiv_append_ofLp_castSucc {n : ℕ} (x : Fin n → ℝ) (μ : ℝ) (j : Fin n) :
    (prodLinearEquiv_append (x, μ)).ofLp (Fin.castSucc j) = x j := by
  rw [prodLinearEquiv_append_ofLp, Fin.snoc_castSucc]

/-- The last coordinate recovers the appended scalar. -/
theorem prodLinearEquiv_append_ofLp_last {n : ℕ} (x : Fin n → ℝ) (μ : ℝ) :
    (prodLinearEquiv_append (x, μ)).ofLp (Fin.last n) = μ := by
  rw [prodLinearEquiv_append_ofLp, Fin.snoc_last]

/-- Prepending a coordinate block commutes with appending the final scalar. -/
theorem Fin.append_prodLinearEquiv_append_ofLp {m n : ℕ}
    (u : Fin m → ℝ) (x : Fin n → ℝ) (μ : ℝ) :
    Fin.append u (prodLinearEquiv_append (x, μ)).ofLp =
      (prodLinearEquiv_append (Fin.append u x, μ)).ofLp := by
  simpa only [prodLinearEquiv_append_ofLp] using Fin.append_snoc u x μ

/-- A dot product with a concatenated vector splits at the coordinate block boundary. -/
theorem Fin.dotProduct_append_blocks {R : Type*} [Semiring R] {m k : ℕ}
    (u : Fin m → R) (v : Fin k → R) (b : Fin (m + k) → R) :
    dotProduct (Fin.append u v) b =
      dotProduct u (fun i => b (Fin.castAdd k i)) +
        dotProduct v (fun j => b (Fin.natAdd m j)) := by
  simp [dotProduct, Fin.sum_univ_add]
