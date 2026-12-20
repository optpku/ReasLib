/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import ReasLib.Analysis.InnerProductSpace.GramSchmidt
import Mathlib.Tactic.Ring

/-!
# Gram determinants and Gram–Schmidt orthogonalization

The Gram matrix of the columns of a real square matrix `A` is `Aᵀ * A`.
For a finite ordered family in a real inner product space, the triangular
change-of-coordinates matrix from the Gram–Schmidt family back to the original
family has unit diagonal. The determinant of the Gram matrix is therefore the
product of the squared norms of the Gram–Schmidt vectors. This also gives
the Gram determinant formula for initial segments of a basis.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 9.1.
-/

@[expose] public section

open InnerProductSpace Module
open scoped BigOperators Matrix

/-- The Gram matrix of Euclidean
matrix columns is the transpose-times-matrix product. -/
lemma Matrix.gram_euclidean_columns {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.gram ℝ (fun j ↦ WithLp.toLp 2 (A.col j)) = Aᵀ * A := by
  -- Expand the Euclidean inner product and matrix multiplication entrywise.
  ext i j
  simp only [Matrix.gram_apply, EuclideanSpace.inner_toLp_toLp, Matrix.mul_apply,
    dotProduct, Matrix.col_apply, Matrix.transpose_apply, star_trivial]
  apply Finset.sum_congr rfl
  intro x hx
  ring

namespace ReasLib.GramSchmidt

universe v

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  [WellFoundedLT ι]
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit upper-triangular
coefficient matrix expressing a family in its Gram-Schmidt family. -/
noncomputable def gramSchmidtChangeMatrix (w : ι → E) : Matrix ι ι ℝ :=
  fun i j ↦ if i = j then 1 else if i < j then
    ⟪gramSchmidt ℝ w i, w j⟫_ℝ / ‖gramSchmidt ℝ w i‖ ^ 2 else 0

omit [Fintype ι] in
/-- The Gram-Schmidt change
matrix has diagonal entries equal to one. -/
lemma gramSchmidtChangeMatrix_apply_self (w : ι → E) (i : ι) :
    gramSchmidtChangeMatrix w i i = 1 := by
  -- The diagonal branch of the coefficient matrix is definitionally one.
  simp [gramSchmidtChangeMatrix]

omit [Fintype ι] in
/-- The Gram-Schmidt change
matrix is upper triangular. -/
lemma gramSchmidtChangeMatrix_blockTriangular (w : ι → E) :
    (gramSchmidtChangeMatrix w).BlockTriangular id := by
  -- An entry below the diagonal reaches the zero branch of the definition.
  intro i j hji
  change j < i at hji
  rw [gramSchmidtChangeMatrix, ite_eq_right hji.ne', ite_eq_right (not_lt.mpr hji.le)]

/-- The Gram-Schmidt change
matrix has determinant one. -/
lemma gramSchmidtChangeMatrix_det (w : ι → E) :
    (gramSchmidtChangeMatrix w).det = 1 := by
  -- Evaluate the determinant of the unit upper-triangular matrix on its diagonal.
  rw [Matrix.det_of_isUpperTriangular (gramSchmidtChangeMatrix_blockTriangular w)]
  simp [gramSchmidtChangeMatrix_apply_self]

/-- Multiplication by the
Gram-Schmidt change matrix reconstructs every vector of the original family. -/
lemma sum_gramSchmidtChangeMatrix_smul (w : ι → E) (j : ι) :
    ∑ i, gramSchmidtChangeMatrix w i j • gramSchmidt ℝ w i = w j := by
  classical
  -- Discard entries above `j`, split off the diagonal, and use the defining decomposition.
  have hsupport :
      ∑ i ∈ insert j (Finset.Iio j),
          gramSchmidtChangeMatrix w i j • gramSchmidt ℝ w i =
        ∑ i, gramSchmidtChangeMatrix w i j • gramSchmidt ℝ w i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hnot
    have hij : j < i := by
      have hne : i ≠ j := by
        intro hij
        subst i
        exact hnot (Finset.mem_insert.mpr (Or.inl rfl))
      have hnotlt : ¬i < j := by
        intro hlt
        exact hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_Iio.mpr hlt)))
      exact lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm
    simp [gramSchmidtChangeMatrix, ne_of_gt hij, not_lt.mpr hij.le]
  rw [← hsupport, Finset.sum_insert Finset.notMem_Iio_self]
  simp only [gramSchmidtChangeMatrix_apply_self, one_smul]
  have hcoeff :
      ∑ i ∈ Finset.Iio j,
          gramSchmidtChangeMatrix w i j • gramSchmidt ℝ w i =
        ∑ i ∈ Finset.Iio j,
          (⟪gramSchmidt ℝ w i, w j⟫_ℝ / ‖gramSchmidt ℝ w i‖ ^ 2) •
            gramSchmidt ℝ w i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hij : i < j := Finset.mem_Iio.mp hi
    simp [gramSchmidtChangeMatrix, hij.ne, hij]
  rw [hcoeff]
  exact (gramSchmidt_def'' ℝ w j).symm

/-- The Gram matrix factors
through the Gram-Schmidt change matrix and the Gram matrix of the orthogonalized family. -/
lemma gram_eq_changeMatrix_transpose_mul (w : ι → E) :
    Matrix.gram ℝ w =
      (gramSchmidtChangeMatrix w)ᵀ * Matrix.gram ℝ (gramSchmidt ℝ w) *
        gramSchmidtChangeMatrix w := by
  -- Expand both matrix products and replace each reconstructed sum by the original vector.
  ext i j
  calc
    (Matrix.gram ℝ w) i j = ⟪w i, w j⟫_ℝ := rfl
    _ = ⟪∑ x, gramSchmidtChangeMatrix w x i • gramSchmidt ℝ w x,
          ∑ y, gramSchmidtChangeMatrix w y j • gramSchmidt ℝ w y⟫_ℝ := by
      rw [sum_gramSchmidtChangeMatrix_smul, sum_gramSchmidtChangeMatrix_smul]
    _ = ∑ x, ∑ y,
          gramSchmidtChangeMatrix w x i *
            ⟪gramSchmidt ℝ w x, gramSchmidt ℝ w y⟫_ℝ *
              gramSchmidtChangeMatrix w y j := by
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = ((gramSchmidtChangeMatrix w)ᵀ * Matrix.gram ℝ (gramSchmidt ℝ w) *
          gramSchmidtChangeMatrix w) i j := by
      have hswap :
          (∑ x, ∑ y,
            gramSchmidtChangeMatrix w x i *
              ⟪gramSchmidt ℝ w x, gramSchmidt ℝ w y⟫_ℝ *
                gramSchmidtChangeMatrix w y j) =
            ∑ y, ∑ x,
              gramSchmidtChangeMatrix w x i *
                ⟪gramSchmidt ℝ w x, gramSchmidt ℝ w y⟫_ℝ *
                  gramSchmidtChangeMatrix w y j := Finset.sum_comm
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.gram_apply,
        Finset.sum_mul] using hswap

omit [Fintype ι] in
/-- The Gram matrix of a
Gram-Schmidt family is diagonal with squared norms on the diagonal. -/
lemma gram_gramSchmidt_eq_diagonal (w : ι → E) :
    Matrix.gram ℝ (gramSchmidt ℝ w) =
      Matrix.diagonal (fun i ↦ ‖gramSchmidt ℝ w i‖ ^ 2) := by
  -- Orthogonality kills off-diagonal entries, while self-inner-products are squared norms.
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.gram_apply]
  · rw [Matrix.gram_apply, Matrix.diagonal_apply_ne _ hij]
    exact gramSchmidt_orthogonal ℝ w hij

/-- The determinant of a real
Gram matrix is the product of the squared norms produced by Gram-Schmidt. -/
lemma det_gram_eq_prod_norm_sq (w : ι → E) :
    (Matrix.gram ℝ w).det = ∏ i, ‖gramSchmidt ℝ w i‖ ^ 2 := by
  -- Take determinants in the triangular Gram factorization and evaluate the diagonal factor.
  rw [gram_eq_changeMatrix_transpose_mul w, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, gramSchmidtChangeMatrix_det,
    gram_gramSchmidt_eq_diagonal, Matrix.det_diagonal, one_mul, mul_one]

/-- A leading principal Gram
determinant is the product of the squared norms of the corresponding ambient Gram-Schmidt vectors. -/
lemma det_gram_finIic_eq_prod_norm_sq {n : ℕ} (C : Basis (Fin n) ℝ E) (j : Fin n) :
    (Matrix.gram ℝ (C ∘ ((↑) : Set.Iic j → Fin n))).det =
      ∏ i : Set.Iic j, ‖gramSchmidt ℝ C i.1‖ ^ 2 := by
  -- Apply the generic determinant identity and identify the restricted Gram-Schmidt vectors.
  calc
    (Matrix.gram ℝ (C ∘ ((↑) : Set.Iic j → Fin n))).det =
        ∏ i : Set.Iic j,
          ‖gramSchmidt ℝ (C ∘ ((↑) : Set.Iic j → Fin n)) i‖ ^ 2 := by
      have hdet := det_gram_eq_prod_norm_sq (ι := Set.Iic j) (E := E)
        (C ∘ ((↑) : Set.Iic j → Fin n))
      refine Eq.trans ?_ hdet
      apply congrArg (fun decEq : DecidableEq (Set.Iic j) =>
        @Matrix.det (Set.Iic j) decEq inferInstance ℝ inferInstance
          (Matrix.gram ℝ (C ∘ ((↑) : Set.Iic j → Fin n))))
      exact Subsingleton.elim _ _
    _ = ∏ i : Set.Iic j, ‖gramSchmidt ℝ C i.1‖ ^ 2 := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [gramSchmidt_restrict_finIic]

end ReasLib.GramSchmidt
