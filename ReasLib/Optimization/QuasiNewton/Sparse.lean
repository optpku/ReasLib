/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order

/-!
# A sparse quasi-Newton matrix

A sparsity pattern masks a secant displacement separately in each row. The
resulting matrix is multiplied entrywise by its transpose, and the squared row
norms are added to the diagonal. A sum-of-squares identity for the quadratic
form gives positive semidefiniteness and shows that positive definiteness is
equivalent to a nonzero determinant.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 5.
-/

public section

namespace Matrix

noncomputable section

variable {n : ℕ}

open Classical in
/-- The sparse-pattern matrix whose `i`-th row keeps the coordinates `s j` with `(i, j) ∈ J`
and sets all other coordinates to zero. -/
def sparsePattern (J : Set (Fin n × Fin n)) (s : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ J then s j else 0

open Classical in
/-- An entry of the sparse-pattern matrix is the corresponding coordinate of `s` on `J`
and zero off `J`. -/
@[simp] theorem sparsePattern_apply
    (J : Set (Fin n × Fin n)) (s : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    sparsePattern J s i j = if (i, j) ∈ J then s j else 0 := by
  simp only [sparsePattern, of_apply]

/-- The Euclidean row vector obtained from `s` by keeping only the entries indexed by the
sparsity pattern `J` in row `i`. -/
def sparsePatternRow (J : Set (Fin n × Fin n)) (s : EuclideanSpace ℝ (Fin n)) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (sparsePattern J s i)

open Classical in
/-- A coordinate of the Euclidean sparse-pattern row is the corresponding coordinate of `s`
on `J` and zero off `J`. -/
@[simp] theorem sparsePatternRow_apply
    (J : Set (Fin n × Fin n)) (s : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    sparsePatternRow J s i j = if (i, j) ∈ J then s j else 0 := by
  simp only [sparsePatternRow, PiLp.toLp_apply, sparsePattern_apply]

/-- The sparse quasi-Newton matrix is the Hadamard product of the sparse-pattern matrix with
its transpose, plus the diagonal matrix of squared Euclidean row lengths. -/
def sparseQuasiNewton (J : Set (Fin n × Fin n)) (s : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  let S := sparsePattern J s
  S ⊙ Sᵀ + diagonal (fun i ↦ dotProduct (sparsePatternRow J s i) (sparsePatternRow J s i))

/-- Each entry is the product of the two transposed masked entries, with the squared row length
added on the diagonal. -/
theorem sparseQuasiNewton_apply
    (J : Set (Fin n × Fin n)) (s : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    sparseQuasiNewton J s i j =
      sparsePatternRow J s i j * sparsePatternRow J s j i +
        if i = j then
          dotProduct (sparsePatternRow J s i) (sparsePatternRow J s i)
        else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [sparseQuasiNewton]
  · simp [sparseQuasiNewton, hij]

/-- The sparse quasi-Newton matrix is symmetric, hence Hermitian over `ℝ`. -/
private lemma sparseQuasiNewton_isHermitian
    (J : Set (Fin n × Fin n)) (s : EuclideanSpace ℝ (Fin n)) :
    (sparseQuasiNewton J s).IsHermitian := by
  -- The entrywise formula is symmetric in `(i, j)`, which is the real-valued Hermitian condition.
  rw [isHermitian_iff_isSymm, IsSymm.ext_iff]
  intro i j
  by_cases hij : i = j
  · subst hij
    simp [sparseQuasiNewton_apply]
  · simp [sparseQuasiNewton_apply, hij, eq_comm, mul_comm]

/-- The squared Euclidean length of a sparse-pattern row is the sum of the squares of its entries. -/
private lemma sparsePatternRow_dotProduct_self
    (J : Set (Fin n × Fin n)) (s : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dotProduct (sparsePatternRow J s i) (sparsePatternRow J s i)
      = ∑ j, (sparsePatternRow J s i j) ^ 2 := by
  -- Expand the Euclidean dot product, then rewrite each product as a square.
  calc
    dotProduct (sparsePatternRow J s i) (sparsePatternRow J s i)
      = ∑ j, sparsePatternRow J s i j * sparsePatternRow J s i j := by
          rfl
    _ = ∑ j, (sparsePatternRow J s i j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j hj
          exact (pow_two _).symm

/-- The doubled diagonal contribution to the quadratic form is twice the sum of the squared
entries of each sparse-pattern row weighted by the square of the corresponding coordinate of `z`. -/
private lemma sparseQuasiNewton_diagonal_sum
    (J : Set (Fin n × Fin n)) (s : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) :
    ∑ i, ∑ j,
      (z i * if i = j then dotProduct (sparsePatternRow J s i) (sparsePatternRow J s i)
        else 0) * z j * 2 =
    2 * ∑ i, ∑ j, z i ^ 2 * (sparsePatternRow J s i j) ^ 2 := by
  -- Collapse the Kronecker-delta term to the diagonal and then distribute the scalar factors.
  calc
    ∑ i, ∑ j,
        (z i * if i = j then dotProduct (sparsePatternRow J s i) (sparsePatternRow J s i)
          else 0) * z j * 2
      = ∑ i,
          (z i * dotProduct (sparsePatternRow J s i) (sparsePatternRow J s i)) * z i * 2 := by
          simp
    _ = ∑ i, (z i * ∑ j, (sparsePatternRow J s i j) ^ 2) * z i * 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [sparsePatternRow_dotProduct_self]
    _ = ∑ i, 2 * ∑ j, z i ^ 2 * (sparsePatternRow J s i j) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          calc
            (z i * ∑ j, (sparsePatternRow J s i j) ^ 2) * z i * 2
                = (∑ j, ((z i * sparsePatternRow J s i j ^ 2) * z i)) * 2 := by
                    rw [Finset.mul_sum, Finset.sum_mul]
            _ = (∑ j, z i ^ 2 * (sparsePatternRow J s i j) ^ 2) * 2 := by
                  congr 1
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
            _ = 2 * ∑ j, z i ^ 2 * (sparsePatternRow J s i j) ^ 2 := by
                  ring
    _ = 2 * ∑ i, ∑ j, z i ^ 2 * (sparsePatternRow J s i j) ^ 2 := by
          rw [Finset.mul_sum]

/-- Exchanging the order of summation rewrites the sum of weighted squares of transposed
sparse-pattern entries as the sum of weighted squares of the original entries. -/
private lemma sparseQuasiNewton_square_sum_swap
    (J : Set (Fin n × Fin n)) (s : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) :
    (∑ i, ∑ j, z j ^ 2 * (sparsePatternRow J s j i) ^ 2)
      = ∑ i, ∑ j, z i ^ 2 * (sparsePatternRow J s i j) ^ 2 := by
  -- This is just the double sum with the two indices exchanged.
  rw [Finset.sum_comm]

/-- The mixed term in the quadratic form is unchanged when the coordinate of `z` is commuted
with the transposed sparse-pattern entry in each summand. -/
private lemma sparseQuasiNewton_cross_sum_comm
    (J : Set (Fin n × Fin n)) (s : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) :
    (∑ i, ∑ j, z i * sparsePatternRow J s i j * sparsePatternRow J s j i * z j * 2)
      = ∑ i, ∑ j, z i * sparsePatternRow J s i j * z j * sparsePatternRow J s j i * 2 := by
  -- Commute the scalar factors inside each summand to match the square expansion.
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  ring

/-- Twice the quadratic form of the sparse quasi-Newton matrix is the sum over ordered pairs
of the squares of the sums of the two weighted transposed row entries. -/
theorem two_mul_dotProduct_sparseQuasiNewton_eq_sum_sq
    (J : Set (Fin n × Fin n)) (s : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) :
    2 * dotProduct z ((sparseQuasiNewton J s).mulVec z) =
      ∑ i, ∑ j, (z i * sparsePatternRow J s i j + z j * sparsePatternRow J s j i) ^ 2 := by
  calc
    2 * dotProduct z ((sparseQuasiNewton J s).mulVec z) =
        ∑ i, ∑ j, z i * sparseQuasiNewton J s i j * z j * 2 := by
      rw [dot_mulVec_eq_sum_sum, Finset.sum_comm, mul_comm 2]
      simp only [Finset.sum_mul]
    _ = (∑ i, ∑ j, z i * sparsePatternRow J s i j * sparsePatternRow J s j i * z j * 2) +
        ∑ i, ∑ j,
          (z i * if i = j then dotProduct (sparsePatternRow J s i) (sparsePatternRow J s i)
            else 0) * z j * 2 := by
      simp only [sparseQuasiNewton_apply, mul_add, add_mul, ← mul_assoc, Finset.sum_add_distrib]
    _ = (∑ i, ∑ j, z i * sparsePatternRow J s i j * z j * sparsePatternRow J s j i * 2) +
        2 * ∑ i, ∑ j, z i ^ 2 * (sparsePatternRow J s i j) ^ 2 := by
      rw [sparseQuasiNewton_cross_sum_comm, sparseQuasiNewton_diagonal_sum]
    _ = (∑ i, ∑ j, z i * sparsePatternRow J s i j * z j * sparsePatternRow J s j i * 2) +
        ((∑ i, ∑ j, z i ^ 2 * (sparsePatternRow J s i j) ^ 2) +
          ∑ i, ∑ j, z j ^ 2 * (sparsePatternRow J s j i) ^ 2) := by
      rw [sparseQuasiNewton_square_sum_swap]
      ring
    _ = ∑ i, ∑ j, (z i * sparsePatternRow J s i j + z j * sparsePatternRow J s j i) ^ 2 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring

/-- The sparse quasi-Newton quadratic form is nonnegative by its finite sum-of-squares expansion. -/
private lemma sparseQuasiNewton_dotProduct_nonneg
    (J : Set (Fin n × Fin n)) (s : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) :
    0 ≤ dotProduct z ((sparseQuasiNewton J s).mulVec z) := by
  -- Apply the sum-of-squares identity and divide away the positive factor `2`.
  have hsum := two_mul_dotProduct_sparseQuasiNewton_eq_sum_sq J s z
  have hnonneg : 0 ≤ 2 * dotProduct z ((sparseQuasiNewton J s).mulVec z) := by
    rw [hsum]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  exact nonneg_of_mul_nonneg_right hnonneg (by norm_num)

/-- The sparse quasi-Newton matrix is positive semidefinite for every pattern `J` and vector `s`,
so its quadratic form is nonnegative on every real test vector. -/
theorem sparseQuasiNewton_posSemidef
    (J : Set (Fin n × Fin n)) (s : EuclideanSpace ℝ (Fin n)) :
    (sparseQuasiNewton J s).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (sparseQuasiNewton_isHermitian J s) ?_
  intro z
  simpa using sparseQuasiNewton_dotProduct_nonneg J s z

/-- The sparse quasi-Newton matrix is positive definite exactly when its determinant is nonzero. -/
theorem sparseQuasiNewton_posDef_iff_det_ne_zero
    (J : Set (Fin n × Fin n)) (s : EuclideanSpace ℝ (Fin n)) :
    (sparseQuasiNewton J s).PosDef ↔ (sparseQuasiNewton J s).det ≠ 0 := by
  exact (sparseQuasiNewton_posSemidef J s).posDef_iff_det_ne_zero

/-- The sparse quasi-Newton matrix is positive definite if its determinant is nonzero. -/
theorem sparseQuasiNewton_posDef
    (J : Set (Fin n × Fin n)) (s : EuclideanSpace ℝ (Fin n))
    (h_det : (sparseQuasiNewton J s).det ≠ 0) :
    (sparseQuasiNewton J s).PosDef := by
  exact (sparseQuasiNewton_posDef_iff_det_ne_zero J s).2 h_det

end

end Matrix
