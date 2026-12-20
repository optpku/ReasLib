/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.PathDifference
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

import ReasLib.Data.Fin.SuccPred

/-!
# The one-dimensional diffusion stiffness matrix

`Matrix.pathStiffness` is the Gram matrix of the discrete first-difference
operator weighted by the conductivity samples and scaled by the inverse mesh
spacing. Its tridiagonal stencil sums the two incident edge weights on the
diagonal and uses the negative shared edge weight for neighboring nodes.

Strictly positive conductivity samples make the stiffness matrix positive
definite because the first-difference operator is injective.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 6.
-/

public section

namespace Matrix

/-- The weighted one-dimensional diffusion stiffness matrix obtained from the conductivity
samples `κ` and the discrete first-difference operator. -/
@[expose] def pathStiffness (n : ℕ) (κ : Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (n + 1 : ℝ) •
    (Matrix.transpose (pathDifference n) * Matrix.diagonal κ * pathDifference n)

/-- The stiffness matrix is the weighted Gram operator of `pathDifference`. -/
theorem pathStiffness_eq_weightedGram (n : ℕ) (κ : Fin (n + 1) → ℝ) :
    pathStiffness n κ =
      (n + 1 : ℝ) •
        (Matrix.transpose (pathDifference n) * Matrix.diagonal κ * pathDifference n) := by
  -- This is the defining formula of `pathStiffness`.
  rfl

/-- Each weighted Gram entry of `pathDifference` is the difference of the two
weighted column values at the endpoints indexed by its row. -/
theorem pathDifference_weightedGram_apply
    (n : ℕ) (κ : Fin (n + 1) → ℝ) (i j : Fin n) :
    (Matrix.transpose (pathDifference n) * Matrix.diagonal κ * pathDifference n) i j =
      (Matrix.diagonal κ * pathDifference n) i.castSucc j -
        (Matrix.diagonal κ * pathDifference n) i.succ j := by
  -- Reassociate so that the transpose of `pathDifference` acts on the weighted column.
  rw [Matrix.mul_assoc]
  -- The owner API already computes this transpose action as a two-point difference.
  simpa [Matrix.mul_apply, Matrix.mulVec_apply_eq_sum] using
    (pathDifference_transpose_mulVec_apply n
      (fun k ↦ (Matrix.diagonal κ * pathDifference n) k j) i)

/-- The tridiagonal stencil of `pathStiffness` has a sum of adjacent conductivity
samples on the diagonal and the negative shared-edge sample on each neighboring
band, all scaled by the inverse mesh spacing `n + 1`. -/
theorem pathStiffness_apply (n : ℕ) (κ : Fin (n + 1) → ℝ) (i j : Fin n) :
    pathStiffness n κ i j =
      (n + 1 : ℝ) *
        (if i = j then
          κ i.castSucc + κ i.succ
        else if i.succ = j.castSucc then
          -κ i.succ
        else if j.succ = i.castSucc then
          -κ j.succ
        else
          0) := by
  rw [pathStiffness_eq_weightedGram, Matrix.smul_apply, smul_eq_mul,
    pathDifference_weightedGram_apply]
  rw [diagonal_mul_pathDifference_apply, diagonal_mul_pathDifference_apply]
  by_cases h_diag : i = j
  · subst j
    have h_succ_cast : i.succ ≠ i.castSucc := (ne_of_lt Fin.castSucc_lt_succ).symm
    simp only [ite_eq_left True.intro, ite_eq_right h_succ_cast, sub_neg_eq_add]
  · have h_cast_diag : i.castSucc ≠ j.castSucc := fun h ↦
      h_diag (Fin.castSucc_injective _ h)
    have h_succ_diag : i.succ ≠ j.succ := fun h ↦ h_diag (Fin.succ_injective _ h)
    by_cases h_upper : i.succ = j.castSucc
    · have h_lower := Fin.succ_ne_castSucc_of_succ_eq_castSucc h_upper
      simp only [ite_eq_right h_cast_diag, ite_eq_right h_lower.symm, ite_eq_left h_upper, ite_eq_right h_diag,
        zero_sub]
    · by_cases h_lower : j.succ = i.castSucc
      · simp only [ite_eq_right h_cast_diag, ite_eq_left h_lower.symm, ite_eq_right h_upper, ite_eq_right h_succ_diag,
          ite_eq_right h_diag, ite_eq_left h_lower, sub_zero]
        rw [h_lower]
      · have h_cast_succ : i.castSucc ≠ j.succ := fun h ↦ h_lower h.symm
        simp only [ite_eq_right h_cast_diag, ite_eq_right h_cast_succ, ite_eq_right h_upper, ite_eq_right h_succ_diag,
          ite_eq_right h_diag, ite_eq_right h_lower, sub_zero, mul_zero]

/-- The diagonal entries of `pathStiffness` are the sums of the adjacent
conductivity samples, scaled by `n + 1`. -/
@[simp]
theorem pathStiffness_apply_diag (n : ℕ) (κ : Fin (n + 1) → ℝ) (i : Fin n) :
    pathStiffness n κ i i = (n + 1 : ℝ) * (κ i.castSucc + κ i.succ) := by
  simpa only [ite_eq_left True.intro] using pathStiffness_apply n κ i i

/-- The superdiagonal entries of `pathStiffness` are the negative right-edge
conductivity samples, scaled by `n + 1`. -/
theorem pathStiffness_apply_of_succ_eq_castSucc
    (n : ℕ) (κ : Fin (n + 1) → ℝ) (i j : Fin n)
    (h_neighbor : i.succ = j.castSucc) :
    pathStiffness n κ i j = -((n + 1 : ℝ) * κ i.succ) := by
  -- The upper-neighbor hypothesis isolates the superdiagonal branch of the stencil.
  have h_diag : i ≠ j := by
    intro h
    subst j
    exact (ne_of_lt Fin.castSucc_lt_succ) h_neighbor.symm
  simpa only [ite_eq_right h_diag, ite_eq_left h_neighbor, mul_neg] using pathStiffness_apply n κ i j

/-- The subdiagonal entries of `pathStiffness` are the negative left-edge
conductivity samples, scaled by `n + 1`. -/
theorem pathStiffness_apply_of_castSucc_eq_succ
    (n : ℕ) (κ : Fin (n + 1) → ℝ) (i j : Fin n)
    (h_neighbor : j.succ = i.castSucc) :
    pathStiffness n κ i j = -((n + 1 : ℝ) * κ j.succ) := by
  -- The lower-neighbor hypothesis isolates the subdiagonal branch of the stencil.
  have h_diag : i ≠ j := by
    intro h
    subst j
    exact (ne_of_lt Fin.castSucc_lt_succ) h_neighbor.symm
  have h_upper : i.succ ≠ j.castSucc := Fin.succ_ne_castSucc_of_succ_eq_castSucc h_neighbor
  simpa only [ite_eq_right h_diag, ite_eq_right h_upper, ite_eq_left h_neighbor, mul_neg]
    using pathStiffness_apply n κ i j

/-- Entries of `pathStiffness` vanish away from the diagonal and the two
nearest-neighbor bands. -/
theorem pathStiffness_apply_eq_zero_of_not_adjacent
    (n : ℕ) (κ : Fin (n + 1) → ℝ) (i j : Fin n)
    (hij : i ≠ j) (h_upper : i.succ ≠ j.castSucc)
    (h_lower : j.succ ≠ i.castSucc) :
    pathStiffness n κ i j = 0 := by
  -- When all three stencil predicates are false, the matrix entry is zero.
  simpa only [ite_eq_right hij, ite_eq_right h_upper, ite_eq_right h_lower, mul_zero]
    using pathStiffness_apply n κ i j

/-- Strict positivity of the conductivity samples yields a positive-definite stiffness matrix. -/
theorem pathStiffness_posDef_of_pos (n : ℕ) (κ : Fin (n + 1) → ℝ) (hκ : ∀ i, 0 < κ i) :
    Matrix.PosDef (pathStiffness n κ) := by
  -- First make the weighted Gram core positive definite using diagonal positivity and injectivity.
  have hdiag : Matrix.PosDef (Matrix.diagonal κ) := by
    simpa using Matrix.PosDef.diagonal hκ
  have hcore :
      Matrix.PosDef
        (Matrix.transpose (pathDifference n) * Matrix.diagonal κ * pathDifference n) := by
    simpa using
      hdiag.conjTranspose_mul_mul_same (B := pathDifference n)
        (pathDifference_mulVec_injective n)
  -- Then scale by the positive mesh factor `(n + 1 : ℝ)`.
  have hscale : 0 < (n + 1 : ℝ) := add_pos_of_nonneg_of_pos n.cast_nonneg zero_lt_one
  simpa [pathStiffness_eq_weightedGram] using hcore.smul hscale

end Matrix
