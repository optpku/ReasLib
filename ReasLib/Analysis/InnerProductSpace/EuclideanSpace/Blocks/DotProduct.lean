/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Dot products of appended coordinate blocks

The dot product of two vectors formed with `Fin.append` is the sum of the
dot products on their two blocks. For the coordinate equivalence that appends
a real scalar to a vector, the resulting dot product is the original vector
dot product plus the product of the appended scalars.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 19.
-/

@[expose] public section

open scoped BigOperators

/-- Dot products add over the two disjoint coordinate blocks of an appended vector. -/
lemma dotProduct_finAppend {R : Type*} [Semiring R] {m n : ℕ}
    (x y : Fin m → R) (u v : Fin n → R) :
    dotProduct (Fin.append x u) (Fin.append y v) = dotProduct x y + dotProduct u v := by
  simp [dotProduct, Fin.sum_univ_add]

/-- The dot product of two packed vector-scalar pairs is the dot product of the vectors plus the
product of the scalars. -/
lemma dotProduct_prodLinearEquiv_append_coord
    {n : ℕ} (p q : (Fin n → ℝ) × ℝ) :
    dotProduct
      (prodLinearEquiv_append_coord (n := n) p)
      (prodLinearEquiv_append_coord (n := n) q) =
      dotProduct p.1 q.1 + p.2 * q.2 := by
  obtain ⟨x, μ⟩ := p
  obtain ⟨y, ν⟩ := q
  rw [prodLinearEquiv_append_coord_apply, prodLinearEquiv_append_coord_apply]
  change dotProduct (Fin.append x (fun _ : Fin 1 => μ)) (Fin.append y (fun _ : Fin 1 => ν)) = _
  rw [dotProduct_finAppend]
  simp [dotProduct]

/-- Pairing with `(x, -1)` subtracts the last coordinate of `y`. -/
private lemma prodLinearEquiv_append_coord.dotProduct_neg_one {n : ℕ}
    (x : Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    dotProduct y (prodLinearEquiv_append_coord (n := n) (x, -1)) =
      dotProduct x ((prodLinearEquiv_append_coord (n := n)).symm y).1 -
        ((prodLinearEquiv_append_coord (n := n)).symm y).2 := by
  rw [dotProduct_comm]
  simpa [sub_eq_add_neg] using
    dotProduct_prodLinearEquiv_append_coord (n := n)
      (x, -1) ((prodLinearEquiv_append_coord (n := n)).symm y)

/-- Pairing with `(x, 0)` ignores the last coordinate of `y`. -/
private lemma prodLinearEquiv_append_coord.dotProduct_zero {n : ℕ}
    (x : Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    dotProduct y (prodLinearEquiv_append_coord (n := n) (x, 0)) =
      dotProduct x ((prodLinearEquiv_append_coord (n := n)).symm y).1 := by
  rw [dotProduct_comm]
  simpa using
    dotProduct_prodLinearEquiv_append_coord (n := n)
      (x, 0) ((prodLinearEquiv_append_coord (n := n)).symm y)
