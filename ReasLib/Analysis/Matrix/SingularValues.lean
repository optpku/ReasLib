/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma, ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import ReasLib.Analysis.InnerProductSpace.SingularValues
public import ReasLib.Analysis.Matrix.Diag
import ReasLib.Analysis.Matrix.EuclideanAction
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Singular values and singular vectors of matrices

For matrices over an `RCLike` field, the Euclidean action gives a decreasing
singular-value sequence, an orthonormal right singular basis, and left
singular vectors that are orthonormal on the nonzero support. These data
give the rectangular factorization and both Gram matrix decompositions.

The singular values of a real rectangular matrix are nonnegative and ordered
decreasingly. They are related to the eigenvalues of the Gram matrix
`Aᵀ * A` by squaring, and the first singular value gives the Euclidean
operator norm. The singular-value sequence vanishes beyond the smaller
matrix dimension, so it can be represented by a finite vector.

The module identifies the sum of squared singular values with the trace
of the Gram matrix, and provides a rectangular diagonal matrix with the
same singular values and trace pairing formulas for such diagonal matrices.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 7.
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Matrix

variable {m n : ℕ}

/-- The eigenvalues of the real Gram matrix `Aᵀ A`, indexed by `Fin n` in decreasing order. -/
noncomputable def transpose_mul_self_eigenvalue_function
    (A : Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  fun i ↦ (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

/-- The `i`-th coordinate of `transpose_mul_self_eigenvalue_function A` is the `i`-th ordered
eigenvalue of the Gram matrix `Aᵀ A`. -/
@[simp] theorem transpose_mul_self_eigenvalue_function_apply
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    transpose_mul_self_eigenvalue_function A i =
      (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  rfl

/-- The Euclidean induced operator norm of a real matrix equals its first singular value. -/
theorem l2_induced_matrix_norm_eq_max_singular_value
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = A.toEuclideanLin.singularValues 0 := by
  -- Rewrite the matrix norm through `toEuclideanLin` and apply the linear-map singular-value
  -- formula.
  simpa [Matrix.l2_opNorm_def] using
    (LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero A.toEuclideanLin)

/-- The square of each singular value of a real matrix equals the corresponding ordered
eigenvalue of its Gram matrix. -/
theorem sq_singular_value_eq_transpose_mul_self_eigenvalue_function
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    A.toEuclideanLin.singularValues i ^ 2 = transpose_mul_self_eigenvalue_function A i := by
  have hadj : LinearMap.adjoint A.toEuclideanLin = A.transpose.toEuclideanLin := by
    simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := A)).symm
  have hcomp :
      LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin =
        (A.transpose * A).toEuclideanLin := by
    -- Normalize the Gram operator of `A.toEuclideanLin` to the matrix-side Gram matrix `Aᵀ A`.
    ext x j
    have hmul :
        (A.transpose * A).toEuclideanLin x =
          A.transpose.toEuclideanLin (A.toEuclideanLin x) := by
      simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using
        (Matrix.toLin_mul_apply
          (v₁ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
          (v₂ := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis)
          (v₃ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
          (A := A.transpose) (B := A) x)
    rw [LinearMap.comp_apply, hadj]
    exact congrArg (fun y => y.ofLp j) hmul.symm
  -- After the Gram rewrite, `sq_singularValues_fin` is exactly the matrix-side eigenvalue claim.
  simpa [transpose_mul_self_eigenvalue_function_apply, Matrix.IsHermitian.eigenvalues₀, hcomp] using
    (LinearMap.sq_singularValues_fin (T := A.toEuclideanLin) (hn := finrank_euclideanSpace)
      (i := Fin.cast (Fintype.card_fin n).symm i))

/-- For a real matrix with positive domain dimension, the largest singular value is the square
root of the largest ordered eigenvalue of its Gram matrix. -/
theorem max_singular_value_eq_sqrt_max_gram_eigenvalue
    (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) :
    A.toEuclideanLin.singularValues 0 =
      Real.sqrt (transpose_mul_self_eigenvalue_function A ⟨0, hn⟩) := by
  rw [← sq_eq_sq₀ (A.toEuclideanLin.singularValues_nonneg 0) (Real.sqrt_nonneg _)]
  rw [Real.sq_sqrt]
  · exact sq_singular_value_eq_transpose_mul_self_eigenvalue_function A ⟨0, hn⟩
  · rw [← sq_singular_value_eq_transpose_mul_self_eigenvalue_function A ⟨0, hn⟩]
    positivity

/-- For a real matrix with positive domain dimension, the Euclidean induced operator norm is
the square root of the largest ordered eigenvalue of its Gram matrix. -/
theorem l2_induced_matrix_norm_eq_sqrt_max_gram_eigenvalue
    (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) :
    ‖A‖ = Real.sqrt (transpose_mul_self_eigenvalue_function A ⟨0, hn⟩) := by
  exact (l2_induced_matrix_norm_eq_max_singular_value A).trans
    (max_singular_value_eq_sqrt_max_gram_eigenvalue A hn)

end Matrix

section

open Matrix

variable {m n : ℕ}

/-- The singular-value function sends a real `m × n` matrix to its vector of `min m n`
singular values in weakly decreasing order. -/
noncomputable def singular_value_function (X : Matrix (Fin m) (Fin n) ℝ) : Fin (min m n) → ℝ :=
  fun i ↦ X.toEuclideanLin.singularValues i

/-- Evaluating `singular_value_function X` at `i` returns the `i`-th singular value of the
Euclidean linear map associated to `X`. -/
@[simp] theorem singular_value_function_apply (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (min m n)) :
    singular_value_function X i = X.toEuclideanLin.singularValues i := by
  rfl

/-- The coordinates of `singular_value_function X` are weakly decreasing along the natural order on
`Fin (min m n)`. -/
theorem singular_value_function_antitone (X : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (singular_value_function X) := by
  intro i j hij
  -- Restrict the canonical antitone singular-value sequence on `ℕ` along `Fin.val`.
  simpa [singular_value_function_apply] using
    X.toEuclideanLin.singularValues_antitone (show (i : ℕ) ≤ (j : ℕ) from hij)

/-- Every coordinate of `singular_value_function X` is nonnegative. -/
theorem singular_value_function_nonneg (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (min m n)) :
    0 ≤ singular_value_function X i := by
  -- Each entry comes from mathlib's nonnegative singular-value sequence.
  simpa [singular_value_function_apply] using X.toEuclideanLin.singularValues_nonneg (i : ℕ)


/-- Singular values of a real matrix vanish at indices greater than or equal to the smaller
matrix dimension. -/
theorem singular_values_eq_zero_of_min_dim_le
    (X : Matrix (Fin m) (Fin n) ℝ) {i : ℕ} (hi : min m n ≤ i) :
    X.toEuclideanLin.singularValues i = 0 := by
  -- Bound the range rank by the domain dimension.
  have hdomain : Module.finrank ℝ X.toEuclideanLin.range ≤ n := by
    simpa [finrank_euclideanSpace] using LinearMap.finrank_range_le X.toEuclideanLin
  -- Bound the range rank by the codomain dimension.
  have hcodomain : Module.finrank ℝ X.toEuclideanLin.range ≤ m := by
    simpa [finrank_euclideanSpace] using Submodule.finrank_le X.toEuclideanLin.range
  -- Past the rank, the singular-value sequence is identically zero.
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
  exact le_trans (le_min hcodomain hdomain) hi

/-- The sum of the first `k` singular values equals the filtered sum over the finite
singular-value vector indexed by the smaller matrix dimension. -/
theorem sum_range_singular_values_eq_sum_fin_min
    (k : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i ∈ Finset.range k, X.toEuclideanLin.singularValues i =
      ∑ i : Fin (min m n) with i.1 < k, X.toEuclideanLin.singularValues i := by
  by_cases hkmn : k ≤ min m n
  · -- When `k` stays inside the finite singular-value vector, reindex `Fin k` into the filtered
    -- subtype of `Fin (min m n)`.
    have hsubtype :
        (∑ i : {j : Fin (min m n) // j.1 < k}, X.toEuclideanLin.singularValues i.1) =
          ∑ i : Fin (min m n) with i.1 < k, X.toEuclideanLin.singularValues i := by
      simpa using
        (Finset.sum_subtype_eq_sum_filter
          (s := (Finset.univ : Finset (Fin (min m n))))
          (f := fun i : Fin (min m n) ↦ X.toEuclideanLin.singularValues i)
          (p := fun i : Fin (min m n) ↦ i.1 < k))
    have hreindex :
        (∑ i : Fin k, X.toEuclideanLin.singularValues i) =
          ∑ i : {j : Fin (min m n) // j.1 < k}, X.toEuclideanLin.singularValues i.1 := by
      simpa using
        (Fintype.sum_equiv (Fin.castLEquiv hkmn)
          (fun i : Fin k ↦ X.toEuclideanLin.singularValues i)
          (fun i : {j : Fin (min m n) // j.1 < k} ↦ X.toEuclideanLin.singularValues i.1)
          (fun i ↦ rfl))
    calc
      ∑ i ∈ Finset.range k, X.toEuclideanLin.singularValues i =
          ∑ i : Fin k, X.toEuclideanLin.singularValues i := by
            simpa using
              (Fin.sum_univ_eq_sum_range (fun i ↦ X.toEuclideanLin.singularValues i) k).symm
      _ = ∑ i : Fin (min m n) with i.1 < k, X.toEuclideanLin.singularValues i := by
            exact hreindex.trans hsubtype
  · have hmnk : min m n ≤ k := le_of_not_ge hkmn
    -- Once `k` passes `min m n`, every extra singular value is zero.
    have htail :
        ∑ i ∈ Finset.Ico (min m n) k, X.toEuclideanLin.singularValues i = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      exact singular_values_eq_zero_of_min_dim_le X (Finset.mem_Ico.mp hi).1
    have hall : ∀ i : Fin (min m n), i.1 < k := by
      intro i
      exact lt_of_lt_of_le i.2 hmnk
    calc
      ∑ i ∈ Finset.range k, X.toEuclideanLin.singularValues i =
          (∑ i ∈ Finset.range (min m n), X.toEuclideanLin.singularValues i) +
            ∑ i ∈ Finset.Ico (min m n) k, X.toEuclideanLin.singularValues i := by
              rw [← Finset.sum_range_add_sum_Ico _ hmnk]
      _ = ∑ i ∈ Finset.range (min m n), X.toEuclideanLin.singularValues i := by
            simp [htail]
      _ = ∑ i : Fin (min m n), X.toEuclideanLin.singularValues i := by
            simpa using
              (Fin.sum_univ_eq_sum_range (fun i ↦ X.toEuclideanLin.singularValues i) (min m n)).symm
      _ = ∑ i : Fin (min m n) with i.1 < k, X.toEuclideanLin.singularValues i := by
            simp [hall]


/-- The trace of the Gram matrix `Xᵀ X` is the sum of the squares of
the singular values of `X`, truncated at `min m n`. -/
lemma sum_sq_singular_values_eq_trace_transpose_mul
    (X : Matrix (Fin m) (Fin n) ℝ) :
    (∑ i : Fin (min m n), X.toEuclideanLin.singularValues i ^ (2 : ℕ)) =
      Matrix.trace (Xᵀ * X) := by
  have htrace_n :
      Matrix.trace (Xᵀ * X) = ∑ i : Fin n, X.toEuclideanLin.singularValues i ^ (2 : ℕ) := by
    let G : Matrix (Fin n) (Fin n) ℝ := Xᵀ * X
    have hcomp :
        LinearMap.adjoint (Matrix.toEuclideanLin X) ∘ₗ Matrix.toEuclideanLin X =
          Matrix.toEuclideanLin G := by
      -- Identify the matrix Gram operator with `T†T` for `T = X.toEuclideanLin`.
      rw [show LinearMap.adjoint (Matrix.toEuclideanLin X) = Matrix.toEuclideanLin Xᵀ by
        simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := X)).symm]
      ext v j
      simp [G, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
      simp
    calc
      Matrix.trace (Xᵀ * X) = G.trace := by
        simp [G]
      _ = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (Matrix.toEuclideanLin G) := by
        rw [LinearMap.trace_eq_matrix_trace ℝ ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis)]
        simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      _ = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (LinearMap.adjoint (Matrix.toEuclideanLin X) ∘ₗ Matrix.toEuclideanLin X) := by
        rw [hcomp]
      _ = ∑ i : Fin n,
            ((Matrix.toEuclideanLin X).isSymmetric_adjoint_comp_self.eigenvalues hn i : ℝ) := by
        simpa using
          ((Matrix.toEuclideanLin X).isSymmetric_adjoint_comp_self).trace_eq_sum_eigenvalues hn
      _ = ∑ i : Fin n, X.toEuclideanLin.singularValues i ^ (2 : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        -- Each Gram eigenvalue is the square of the corresponding singular value.
        simpa using (LinearMap.sq_singularValues_fin (T := X.toEuclideanLin) hn i).symm
  by_cases hmn : m ≤ n
  · let f : ℕ → ℝ := fun i ↦ X.toEuclideanLin.singularValues i ^ (2 : ℕ)
    have htrace_range : Matrix.trace (Xᵀ * X) = Finset.sum (Finset.range n) f := by
      exact htrace_n.trans (by simpa [f] using (Fin.sum_univ_eq_sum_range f n))
    have htail : Finset.sum (Finset.Ico m n) f = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : m ≤ i := (Finset.mem_Ico.mp hi).1
      have hfinrank : Module.finrank ℝ X.toEuclideanLin.range ≤ m := by
        simpa using (Submodule.finrank_le X.toEuclideanLin.range)
      have hzero : X.toEuclideanLin.singularValues i = 0 := by
        -- Past the codomain dimension, the singular values of a rectangular `m × n` matrix vanish.
        rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
        exact le_trans hfinrank hi'
      simp [hzero]
    -- When `m ≤ n`, split the full `n`-sum into the first `m` terms and the zero tail.
    rw [htrace_range, ← Finset.sum_range_add_sum_Ico f hmn, htail, add_zero]
    rw [Nat.min_eq_left hmn]
    simpa [f] using (Fin.sum_univ_eq_sum_range f m)
  · have hnm : n ≤ m := le_of_not_ge hmn
    -- When `n ≤ m`, the `min m n` truncation already includes every singular value coming from the
    -- domain dimension.
    rw [Nat.min_eq_right hnm]
    exact htrace_n.symm

noncomputable section

/-- The rectangular diagonal matrix whose diagonal entries are the ordered singular values of a
real `m × n` matrix. -/
def singular_value_diagonal_matrix (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.rectangularDiagonal (singular_value_function X)

/-- The entries of `singular_value_diagonal_matrix X` are the ordered singular values of `X` on the
common diagonal and `0` away from that diagonal. -/
theorem singular_value_diagonal_matrix_apply (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (j : Fin n) :
    singular_value_diagonal_matrix X i j =
      if h : i.1 = j.1 then
        singular_value_function X ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩
      else 0 := by
  -- This is the defining evaluation rule for the rectangular diagonal singular-value matrix.
  rfl

/-- Multiplying the transpose of the rectangular singular-value diagonal
matrix of `X` with that of `Y` yields the diagonal matrix of pointwise singular-value products,
followed by a zero tail when `n > min m n`. -/
lemma singular_value_diagonal_matrix_transpose_mul
    (X Y : Matrix (Fin m) (Fin n) ℝ) :
    (singular_value_diagonal_matrix X)ᵀ * singular_value_diagonal_matrix Y =
      Matrix.diagonal
        (fun j : Fin n ↦
          if h : j.1 < min m n then
            singular_value_function X ⟨j.1, h⟩ * singular_value_function Y ⟨j.1, h⟩
          else 0) := by
  -- Compute the product entrywise and isolate the unique common diagonal contribution.
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.mul_apply]
    by_cases hi : i.1 < m
    · let ii : Fin m := ⟨i.1, hi⟩
      rw [Fintype.sum_eq_single ii]
      · -- On the diagonal, the unique surviving term is the matching singular-value product.
        have hmin : i.1 < min m n := Nat.lt_min.mpr ⟨hi, i.2⟩
        rw [Matrix.diagonal_apply, ite_eq_left rfl]
        simp [singular_value_diagonal_matrix, hmin, ii]
      · intro k hk
        -- Every nonmatching row index forces one of the rectangular diagonal entries to vanish.
        have hk' : k.1 ≠ i.1 := by
          intro hki
          apply hk
          ext
          exact hki
        simp [singular_value_diagonal_matrix, hk']
    · have hk' : ∀ k : Fin m, k.1 ≠ i.1 := by
        intro k hki
        exact hi (hki ▸ k.2)
      have hsum :
          (∑ k : Fin m,
              ((singular_value_diagonal_matrix X)ᵀ i k) *
                singular_value_diagonal_matrix Y k i) = 0 := by
        -- If the ambient column index lies past `m`, there is no matching row index at all.
        apply Fintype.sum_eq_zero
        intro k
        simp [singular_value_diagonal_matrix, hk' k]
      have hmin : ¬ i.1 < min m n := by
        intro h
        exact hi (Nat.lt_of_lt_of_le h (Nat.min_le_left _ _))
      rw [Matrix.diagonal_apply, ite_eq_left rfl]
      simpa [hmin] using hsum
  · rw [Matrix.diagonal_apply]
    have hmul :
        (((singular_value_diagonal_matrix X)ᵀ * singular_value_diagonal_matrix Y) i j) = 0 := by
      rw [Matrix.mul_apply]
      by_cases hi : i.1 < m
      · let ii : Fin m := ⟨i.1, hi⟩
        rw [Fintype.sum_eq_single ii]
        · -- Off the diagonal, the candidate surviving term still vanishes because `i ≠ j`.
          have hij' : ii.1 ≠ j.1 := by
            intro h
            apply hij
            ext
            simpa [ii] using h
          simp [singular_value_diagonal_matrix, hij']
        · intro k hk
          have hk' : k.1 ≠ i.1 := by
            intro hki
            apply hk
            ext
            exact hki
          simp [singular_value_diagonal_matrix, hk']
      · have hk' : ∀ k : Fin m, k.1 ≠ i.1 := by
          intro k hki
          exact hi (hki ▸ k.2)
        have hsum :
            (∑ k : Fin m,
                ((singular_value_diagonal_matrix X)ᵀ i k) *
                  singular_value_diagonal_matrix Y k j) = 0 := by
          -- Again, if the would-be matching row is unavailable, every term is forced to zero.
          apply Fintype.sum_eq_zero
          intro k
          simp [singular_value_diagonal_matrix, hk' k]
        simpa using hsum
    rw [ite_eq_right hij]
    exact hmul

/-- The trace pairing of two rectangular singular-value diagonal matrices
is exactly the Euclidean dot product of their singular-value vectors. -/
lemma trace_singular_value_diagonal_matrix_transpose_mul
    (X Y : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace ((singular_value_diagonal_matrix X)ᵀ * singular_value_diagonal_matrix Y) =
      dotProduct (singular_value_function X) (singular_value_function Y) := by
  -- Rewrite the product as a diagonal matrix, then split off the zero tail beyond `min m n`.
  let f : ℕ → ℝ := fun j ↦
    if h : j < min m n then
      singular_value_function X ⟨j, h⟩ * singular_value_function Y ⟨j, h⟩
    else 0
  rw [singular_value_diagonal_matrix_transpose_mul, Matrix.trace_diagonal, dotProduct]
  have hmin : min m n ≤ n := Nat.min_le_right _ _
  have hhead :
      (∑ j ∈ Finset.range (min m n), f j) =
        ∑ i : Fin (min m n), singular_value_function X i * singular_value_function Y i := by
    -- On the genuine diagonal range, every `if` branch is the singular-value product.
    have hfin :
        (∑ i : Fin (min m n), f i) =
          ∑ i : Fin (min m n), singular_value_function X i * singular_value_function Y i := by
      apply Finset.sum_congr rfl
      intro i hi
      show f i = singular_value_function X i * singular_value_function Y i
      dsimp [f]
      rw [ite_eq_left i.2]
    calc
      (∑ j ∈ Finset.range (min m n), f j) = ∑ i : Fin (min m n), f i := by
        exact (Fin.sum_univ_eq_sum_range f (min m n)).symm
      _ = ∑ i : Fin (min m n), singular_value_function X i * singular_value_function Y i := hfin
  have htail :
      (∑ j ∈ Finset.Ico (min m n) n, f j) = 0 := by
    -- Past `min m n`, the diagonal tail is identically zero.
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : ¬ j < min m n := by
      exact not_lt_of_ge (Finset.mem_Ico.mp hj).1
    show f j = 0
    simpa [f] using (dite_eq_right hj' : (if h : j < min m n then
      singular_value_function X ⟨j, h⟩ * singular_value_function Y ⟨j, h⟩ else 0) = 0)
  calc
    (∑ i : Fin n, f i)
      = ∑ j ∈ Finset.range n, f j := by
          exact Fin.sum_univ_eq_sum_range f n
    _ = (∑ j ∈ Finset.range (min m n), f j) +
          (∑ j ∈ Finset.Ico (min m n) n, f j) := by
              symm
              exact Finset.sum_range_add_sum_Ico _ hmin
    _ = ∑ i : Fin (min m n), singular_value_function X i * singular_value_function Y i := by
          rw [hhead, htail, add_zero]

/-- The Frobenius self-pairing `Tr(Xᵀ X)` is the self-dot-product of the
ordered singular-value vector. -/
lemma trace_transpose_mul_eq_dotProduct_singular_value_function
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (Xᵀ * X) =
      dotProduct (singular_value_function X) (singular_value_function X) := by
  -- Rewrite the singular-value square sum as a Euclidean self-pairing.
  rw [dotProduct]
  symm
  simpa [pow_two, singular_value_function_apply] using
    sum_sq_singular_values_eq_trace_transpose_mul X

end

namespace Matrix

open Module

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Singular values of an `m × n` matrix, defined as the singular values of its associated
linear map between Euclidean spaces. -/
noncomputable def singularValues (A : Matrix m n 𝕜) : ℕ →₀ ℝ :=
  A.toEuclideanLin.singularValues

/-- The matrix singular-value sequence is the sequence of its Euclidean linear map. -/
@[simp]
theorem singularValues_toEuclideanLin (A : Matrix m n 𝕜) :
    A.singularValues = A.toEuclideanLin.singularValues :=
  rfl

/-- Singular values are nonnegative. -/
theorem singularValues_nonneg (A : Matrix m n 𝕜) (i : ℕ) : 0 ≤ A.singularValues i :=
  A.toEuclideanLin.singularValues_nonneg i

/-- Singular values are arranged in weakly decreasing order. -/
theorem singularValues_antitone (A : Matrix m n 𝕜) : Antitone A.singularValues :=
  A.toEuclideanLin.singularValues_antitone

/-- At indices below the column dimension, the singular values are the square roots of the
corresponding ordered eigenvalues of `A†A`. -/
theorem singularValues_fin (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    A.singularValues i =
      √(A.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace i) :=
  A.toEuclideanLin.singularValues_fin finrank_euclideanSpace i

/-- The singular-value sequence vanishes at indices at least the column dimension. -/
theorem singularValues_of_card_le (A : Matrix m n 𝕜) {i : ℕ} (hi : Fintype.card n ≤ i) :
    A.singularValues i = 0 := by
  have hfin : finrank 𝕜 (EuclideanSpace 𝕜 n) ≤ i := by
    simpa [finrank_euclideanSpace] using hi
  exact A.toEuclideanLin.singularValues_of_finrank_le hfin

/-- On the first `dim(domain)` indices, singular values square to the eigenvalues of `A†A`. -/
theorem sq_singularValues_fin (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    A.singularValues i ^ 2 =
      A.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace i :=
  A.toEuclideanLin.sq_singularValues_fin finrank_euclideanSpace i

/--
For each index below the column dimension, the squared singular value is an eigenvalue
of the positive self-adjoint operator `A†A`.
-/
theorem hasEigenvalue_adjoint_comp_self_sq_singularValues
    (A : Matrix m n 𝕜) {i : ℕ} (hi : i < Fintype.card n) :
    Module.End.HasEigenvalue (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin)
      (A.singularValues i ^ 2) := by
  have hfin : i < finrank 𝕜 (EuclideanSpace 𝕜 n) := by
    simpa [finrank_euclideanSpace] using hi
  exact A.toEuclideanLin.hasEigenvalue_adjoint_comp_self_sq_singularValues hfin

/-- For each index below the column dimension, the squared singular value is an eigenvalue
of the Euclidean linear map associated to the Gram matrix `Aᴴ * A`. -/
theorem hasEigenvalue_conjTranspose_mul_self_sq_singularValues [DecidableEq m]
    (A : Matrix m n 𝕜) {i : ℕ} (hi : i < Fintype.card n) :
    Module.End.HasEigenvalue (Aᴴ * A).toEuclideanLin (A.singularValues i ^ 2) := by
  rw [conjTranspose_mul_self_toEuclideanLin]
  exact A.hasEigenvalue_adjoint_comp_self_sq_singularValues hi

/-- The support of the singular-value sequence is the initial segment of length equal to
the rank of the associated linear map. -/
theorem support_singularValues (A : Matrix m n 𝕜) :
    A.singularValues.support = Finset.range (finrank 𝕜 A.toEuclideanLin.range) :=
  A.toEuclideanLin.support_singularValues

/-- A singular value is positive exactly before the rank of the associated linear map. -/
theorem singularValues_pos_iff_lt_finrank_range (A : Matrix m n 𝕜) {i : ℕ} :
    0 < A.singularValues i ↔ i < finrank 𝕜 A.toEuclideanLin.range :=
  A.toEuclideanLin.singularValues_pos_iff_lt_finrank_range

/-- A singular value vanishes exactly at or after the rank of the associated linear map. -/
theorem singularValues_eq_zero_iff_le_finrank_range (A : Matrix m n 𝕜) {i : ℕ} :
    A.singularValues i = 0 ↔ finrank 𝕜 A.toEuclideanLin.range ≤ i :=
  A.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range

/-- A matrix has injective associated map iff all domain-indexed singular values are positive. -/
theorem injective_toEuclideanLin_iff_singularValues_pos (A : Matrix m n 𝕜) :
    Function.Injective A.toEuclideanLin ↔ ∀ i < Fintype.card n, 0 < A.singularValues i := by
  simpa [finrank_euclideanSpace]
    using A.toEuclideanLin.injective_iff_forall_lt_finrank_singularValues_pos

/--
The right singular vectors form the ordered orthonormal eigenbasis of `A†A`.
-/
noncomputable def rightSingularVectorBasis (A : Matrix m n 𝕜) :
    OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n) :=
  A.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace

/--
The right singular vectors diagonalize `A†A`, with eigenvalues equal to squared singular values:
`A†A v_i = s_i^2 v_i`.
-/
theorem adjoint_comp_self_apply_rightSingularVectorBasis
    (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin)
        (A.rightSingularVectorBasis i) =
      ((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.rightSingularVectorBasis i := by
  rw [rightSingularVectorBasis]
  have h :=
    A.toEuclideanLin.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis
      finrank_euclideanSpace i
  rw [← A.sq_singularValues_fin i] at h
  exact h

/--
The left singular vector at index `i` is `s_i⁻¹ A v_i`, with value zero when `s_i = 0`.
-/
noncomputable def leftSingularVector (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    EuclideanSpace 𝕜 m :=
  (((A.singularValues i : ℝ) : 𝕜)⁻¹) • A.toEuclideanLin (A.rightSingularVectorBasis i)

/-- The matrix sends `v_i` to `s_i u_i` when the singular value `s_i` is nonzero. -/
theorem apply_rightSingularVectorBasis_eq_smul_leftSingularVector
    (A : Matrix m n 𝕜) {i : Fin (Fintype.card n)} (hi : A.singularValues i ≠ 0) :
    A.toEuclideanLin (A.rightSingularVectorBasis i) =
      ((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i := by
  unfold leftSingularVector
  rw [smul_smul]
  have hci : ((A.singularValues i : ℝ) : 𝕜) ≠ 0 := by
    simpa only [ne_eq, RCLike.ofReal_eq_zero] using hi
  rw [mul_inv_cancel₀ hci]
  simp

/-- Right singular vectors with zero singular value lie in the kernel of `A`. -/
theorem apply_rightSingularVectorBasis_eq_zero_of_singularValues_eq_zero
    (A : Matrix m n 𝕜) {i : Fin (Fintype.card n)} (hi : A.singularValues i = 0) :
    A.toEuclideanLin (A.rightSingularVectorBasis i) = 0 := by
  have hker :
      A.rightSingularVectorBasis i ∈
        (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin).ker := by
    have hzero : A.toEuclideanLin.singularValues (i : ℕ) = 0 := by
      simpa [Matrix.singularValues] using hi
    rw [LinearMap.mem_ker]
    rw [A.adjoint_comp_self_apply_rightSingularVectorBasis i]
    simp [hzero]
  have hkerA : A.rightSingularVectorBasis i ∈ A.toEuclideanLin.ker := by
    simpa [LinearMap.ker_adjoint_comp_self] using hker
  exact LinearMap.mem_ker.mp hkerA

/--
The matrix sends each right singular vector `v_i` to `s_i u_i`, including when `s_i = 0`.
-/
theorem apply_rightSingularVectorBasis_eq_smul_leftSingularVector'
    (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    A.toEuclideanLin (A.rightSingularVectorBasis i) =
      ((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i := by
  by_cases hi : A.singularValues i = 0
  · rw [A.apply_rightSingularVectorBasis_eq_zero_of_singularValues_eq_zero hi]
    rw [hi]
    simp
  · exact A.apply_rightSingularVectorBasis_eq_smul_leftSingularVector hi

/-- Applying `A` to a right singular vector has norm equal to the corresponding singular value. -/
theorem norm_apply_rightSingularVectorBasis
    (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    ‖A.toEuclideanLin (A.rightSingularVectorBasis i)‖ = A.singularValues i := by
  refine (sq_eq_sq₀ (norm_nonneg _) (A.singularValues_nonneg i)).mp ?_
  calc
    ‖A.toEuclideanLin (A.rightSingularVectorBasis i)‖ ^ 2 =
        RCLike.re (inner 𝕜 (A.toEuclideanLin (A.rightSingularVectorBasis i))
          (A.toEuclideanLin (A.rightSingularVectorBasis i))) := by
      exact norm_sq_eq_re_inner (𝕜 := 𝕜) _
    _ = RCLike.re (inner 𝕜
          ((LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin)
            (A.rightSingularVectorBasis i))
          (A.rightSingularVectorBasis i)) := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    _ = RCLike.re (inner 𝕜
          (((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.rightSingularVectorBasis i)
          (A.rightSingularVectorBasis i)) := by
      rw [A.adjoint_comp_self_apply_rightSingularVectorBasis i]
    _ = A.singularValues i ^ 2 := by
      simp [inner_smul_left, OrthonormalBasis.norm_eq_one, RCLike.ofReal_pow]

/-- The singular quotient of a right singular basis vector equals its corresponding singular value,
including when that singular value is zero. -/
theorem singularQuotient_rightSingularVectorBasis
    (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    LinearMap.singularQuotient A.toEuclideanLin (A.rightSingularVectorBasis i) =
      A.singularValues i := by
  unfold LinearMap.singularQuotient
  rw [A.norm_apply_rightSingularVectorBasis i]
  simp

/-- A left singular vector indexed by a nonzero singular value has norm one. -/
theorem norm_leftSingularVector_of_singularValues_ne_zero
    (A : Matrix m n 𝕜) {i : Fin (Fintype.card n)} (hi : A.singularValues i ≠ 0) :
    ‖A.leftSingularVector i‖ = 1 := by
  unfold leftSingularVector
  rw [norm_smul]
  rw [A.norm_apply_rightSingularVectorBasis i]
  have hpos : 0 < A.singularValues i := lt_of_le_of_ne' (A.singularValues_nonneg i) hi
  rw [norm_inv, RCLike.norm_ofReal, abs_of_pos hpos]
  exact inv_mul_cancel₀ hi

/--
The family of left singular vectors restricted to indices with nonzero singular values
is orthonormal.
-/
theorem orthonormal_leftSingularVector_of_singularValues_ne_zero
    (A : Matrix m n 𝕜) :
    Orthonormal 𝕜
      (fun i : { i : Fin (Fintype.card n) // A.singularValues i ≠ 0 } =>
        A.leftSingularVector i) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl, ite_true, inner_self_eq_norm_sq_to_K,
      A.norm_leftSingularVector_of_singularValues_ne_zero i.property, one_pow, RCLike.ofReal_one]
  · have hne : (i : Fin (Fintype.card n)) ≠ (j : Fin (Fintype.card n)) := by
      intro hval
      exact hij (Subtype.ext hval)
    have hmap :
        inner 𝕜 (A.toEuclideanLin (A.rightSingularVectorBasis i))
            (A.toEuclideanLin (A.rightSingularVectorBasis j)) = 0 := by
      calc
        inner 𝕜 (A.toEuclideanLin (A.rightSingularVectorBasis i))
            (A.toEuclideanLin (A.rightSingularVectorBasis j)) =
            inner 𝕜 ((LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin)
              (A.rightSingularVectorBasis i)) (A.rightSingularVectorBasis j) := by
          rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
        _ = inner 𝕜
            (((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.rightSingularVectorBasis i)
            (A.rightSingularVectorBasis j) := by
          rw [A.adjoint_comp_self_apply_rightSingularVectorBasis i]
        _ = 0 := by
          rw [inner_smul_left]
          simp [A.rightSingularVectorBasis.inner_eq_zero hne]
    rw [if_neg hij]
    unfold leftSingularVector
    rw [inner_smul_left, inner_smul_right, hmap]
    simp

/--
Operator-action form of the finite-dimensional SVD reconstruction: expanding `x` in the right
singular-vector orthonormal basis and applying `A` gives the sum of the singular-value weighted
left singular vectors.
-/
theorem toEuclideanLin_apply_eq_sum_singularValue_leftSingularVector
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    A.toEuclideanLin x =
      ∑ i : Fin (Fintype.card n),
        A.rightSingularVectorBasis.repr x i •
          (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) := by
  calc
    A.toEuclideanLin x =
        A.toEuclideanLin
          (∑ i : Fin (Fintype.card n),
            A.rightSingularVectorBasis.repr x i • A.rightSingularVectorBasis i) := by
      rw [A.rightSingularVectorBasis.sum_repr x]
    _ = ∑ i : Fin (Fintype.card n),
          A.rightSingularVectorBasis.repr x i •
            A.toEuclideanLin (A.rightSingularVectorBasis i) := by
      simp [map_sum, map_smul]
    _ = ∑ i : Fin (Fintype.card n),
          A.rightSingularVectorBasis.repr x i •
            (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [A.apply_rightSingularVectorBasis_eq_smul_leftSingularVector' i]

/--
Rank-one form of the SVD reconstruction after applying to a vector:
`A x = Σ i, s_i (u_i ⊗ v_i*) x`.
-/
theorem toEuclideanLin_apply_eq_sum_singularValue_rankOne
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    A.toEuclideanLin x =
      ∑ i : Fin (Fintype.card n),
        (((A.singularValues i : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (A.leftSingularVector i) (A.rightSingularVectorBasis i)) x := by
  rw [A.toEuclideanLin_apply_eq_sum_singularValue_leftSingularVector x]
  simp only [OrthonormalBasis.repr_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change
    inner 𝕜 (A.rightSingularVectorBasis i) x •
        (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) =
      ((A.singularValues i : ℝ) : 𝕜) •
        (inner 𝕜 (A.rightSingularVectorBasis i) x • A.leftSingularVector i)
  rw [smul_smul, smul_smul]
  exact congrArg (fun c : 𝕜 ↦ c • A.leftSingularVector i) (mul_comm _ _)

/--
Literal matrix form of the SVD reconstruction:
`A = Σ i, s_i • vecMulVec u_i (star v_i)`, i.e. `A = Σ i s_i u_i v_iᴴ`.
-/
theorem eq_sum_singularValue_vecMulVec (A : Matrix m n 𝕜) :
    A =
      ∑ i : Fin (Fintype.card n),
        ((A.singularValues i : ℝ) : 𝕜) •
          Matrix.vecMulVec (A.leftSingularVector i) (star (A.rightSingularVectorBasis i)) := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [A.toEuclideanLin_apply_eq_sum_singularValue_rankOne x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecMulVec_star_toEuclideanLin_eq_rankOne]
  rfl

/-- The matrix whose columns are the left singular vectors, with zero columns at zero singular
values and orthonormal columns on the nonzero support. -/
noncomputable def leftSingularMatrix (A : Matrix m n 𝕜) :
    Matrix m (Fin (Fintype.card n)) 𝕜 :=
  (EuclideanSpace.basisFun m 𝕜).toBasis.toMatrix A.leftSingularVector

/-- The square diagonal factor indexed by the column cardinality, with diagonal entries equal
to the singular values of `A` cast to the scalar field. -/
noncomputable def singularValueDiagonalMatrix (A : Matrix m n 𝕜) :
    Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) 𝕜 :=
  Matrix.diagonal fun i => ((A.singularValues i : ℝ) : 𝕜)

/-- Matrix with columns equal to the right singular vectors used in the SVD reconstruction. -/
noncomputable def rightSingularMatrix (A : Matrix m n 𝕜) :
    Matrix n (Fin (Fintype.card n)) 𝕜 :=
  (EuclideanSpace.basisFun n 𝕜).toBasis.toMatrix A.rightSingularVectorBasis

/-- The right-singular-vector matrix has orthonormal columns: `VᴴV = I`. -/
theorem rightSingularMatrix_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    A.rightSingularMatrixᴴ * A.rightSingularMatrix = 1 := by
  simp [rightSingularMatrix]

/-- The right-singular-vector matrix satisfies `VVᴴ = I` on the original column index type. -/
theorem rightSingularMatrix_mul_conjTranspose (A : Matrix m n 𝕜) :
    A.rightSingularMatrix * A.rightSingularMatrixᴴ = 1 := by
  simp [rightSingularMatrix]

/--
Rectangular matrix form of the SVD reconstruction:
`A = U * Σ * Vᴴ`, where the columns of `U` and `V` are the chosen left and right singular vectors
and `Σ` is diagonal with entries `s_i`. The columns of `U` indexed by nonzero singular values
are orthonormal, and the remaining columns are zero.
-/
theorem eq_leftSingularMatrix_mul_diagonal_mul_conjTranspose_rightSingularMatrix
    (A : Matrix m n 𝕜) :
    A =
      A.leftSingularMatrix * A.singularValueDiagonalMatrix *
        A.rightSingularMatrixᴴ := by
  nth_rw 1 [A.eq_sum_singularValue_vecMulVec]
  ext a b
  simp [leftSingularMatrix, singularValueDiagonalMatrix, rightSingularMatrix,
    Matrix.mul_apply, Matrix.diagonal, sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Basis.toMatrix_apply, EuclideanSpace.basisFun_repr, RCLike.real_smul_eq_coe_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/--
Operator-action form of the right Gram decomposition:
`A† A x = Σ i, s_i^2 (v_i ⊗ v_i*) x`.
-/
theorem adjoint_comp_self_apply_eq_sum_sq_singularValue_rankOne
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) x =
      ∑ i : Fin (Fintype.card n),
        (((A.singularValues i ^ 2 : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (A.rightSingularVectorBasis i) (A.rightSingularVectorBasis i)) x := by
  calc
    (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) x =
        (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin)
          (∑ i : Fin (Fintype.card n),
            A.rightSingularVectorBasis.repr x i • A.rightSingularVectorBasis i) := by
      rw [A.rightSingularVectorBasis.sum_repr x]
    _ = ∑ i : Fin (Fintype.card n),
          A.rightSingularVectorBasis.repr x i •
            (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin)
              (A.rightSingularVectorBasis i) := by
      simp [map_sum, map_smul]
    _ = ∑ i : Fin (Fintype.card n),
          A.rightSingularVectorBasis.repr x i •
            (((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.rightSingularVectorBasis i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [A.adjoint_comp_self_apply_rightSingularVectorBasis i]
    _ = ∑ i : Fin (Fintype.card n),
        (((A.singularValues i ^ 2 : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (A.rightSingularVectorBasis i) (A.rightSingularVectorBasis i)) x := by
      simp only [OrthonormalBasis.repr_apply_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change
        inner 𝕜 (A.rightSingularVectorBasis i) x •
            (((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.rightSingularVectorBasis i) =
          ((A.singularValues i ^ 2 : ℝ) : 𝕜) •
            (inner 𝕜 (A.rightSingularVectorBasis i) x • A.rightSingularVectorBasis i)
      rw [smul_smul, smul_smul]
      exact congrArg (fun c : 𝕜 ↦ c • A.rightSingularVectorBasis i) (mul_comm _ _)

/--
The right Gram matrix is a sum of right singular-vector outer products:
`Aᴴ * A = Σ i, s_i^2 • vecMulVec v_i (star v_i)`.
-/
theorem conjTranspose_mul_self_eq_sum_sq_singularValue_vecMulVec [DecidableEq m]
    (A : Matrix m n 𝕜) :
    Aᴴ * A =
      ∑ i : Fin (Fintype.card n),
        ((A.singularValues i ^ 2 : ℝ) : 𝕜) •
          Matrix.vecMulVec (A.rightSingularVectorBasis i) (star (A.rightSingularVectorBasis i)) := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [A.conjTranspose_mul_self_toEuclideanLin]
  rw [A.adjoint_comp_self_apply_eq_sum_sq_singularValue_rankOne x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecMulVec_star_toEuclideanLin_eq_rankOne]
  rfl

/--
Operator-action form of the left Gram decomposition:
`A A† y = Σ i, s_i^2 (u_i ⊗ u_i*) y`.
-/
theorem self_adjoint_apply_eq_sum_sq_singularValue_leftRankOne
    (A : Matrix m n 𝕜) (y : EuclideanSpace 𝕜 m) :
    (A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin) y =
      ∑ i : Fin (Fintype.card n),
        (((A.singularValues i ^ 2 : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (A.leftSingularVector i) (A.leftSingularVector i)) y := by
  calc
    (A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin) y =
        A.toEuclideanLin (LinearMap.adjoint A.toEuclideanLin y) := rfl
    _ = ∑ i : Fin (Fintype.card n),
          A.rightSingularVectorBasis.repr (LinearMap.adjoint A.toEuclideanLin y) i •
            (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) := by
      rw [A.toEuclideanLin_apply_eq_sum_singularValue_leftSingularVector]
    _ = ∑ i : Fin (Fintype.card n),
          inner 𝕜 (A.rightSingularVectorBasis i) (LinearMap.adjoint A.toEuclideanLin y) •
            (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) := by
      simp only [OrthonormalBasis.repr_apply_apply]
    _ = ∑ i : Fin (Fintype.card n),
          inner 𝕜 (A.toEuclideanLin (A.rightSingularVectorBasis i)) y •
            (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.adjoint_inner_right]
    _ = ∑ i : Fin (Fintype.card n),
          inner 𝕜 (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) y •
            (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [A.apply_rightSingularVectorBasis_eq_smul_leftSingularVector' i]
    _ = ∑ i : Fin (Fintype.card n),
        (((A.singularValues i ^ 2 : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (A.leftSingularVector i) (A.leftSingularVector i)) y := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change
        inner 𝕜 (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) y •
            (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) =
          ((A.singularValues i ^ 2 : ℝ) : 𝕜) •
            (inner 𝕜 (A.leftSingularVector i) y • A.leftSingularVector i)
      rw [inner_smul_left, smul_smul, smul_smul]
      simp only [RCLike.conj_ofReal, RCLike.ofReal_pow]
      rw [pow_two]
      ring_nf

/--
The left Gram matrix is a sum of left singular-vector outer products:
`A * Aᴴ = Σ i, s_i^2 • vecMulVec u_i (star u_i)`.
-/
theorem mul_conjTranspose_eq_sum_sq_singularValue_vecMulVec [DecidableEq m]
    (A : Matrix m n 𝕜) :
    A * Aᴴ =
      ∑ i : Fin (Fintype.card n),
        ((A.singularValues i ^ 2 : ℝ) : 𝕜) •
          Matrix.vecMulVec (A.leftSingularVector i) (star (A.leftSingularVector i)) := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro y
  rw [A.mul_conjTranspose_toEuclideanLin]
  rw [A.self_adjoint_apply_eq_sum_sq_singularValue_leftRankOne y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecMulVec_star_toEuclideanLin_eq_rankOne]
  rfl

/-- The left singular vectors satisfy `A A† u_i = s_i² u_i`. -/
theorem self_adjoint_apply_leftSingularVector
    (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    (A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin) (A.leftSingularVector i) =
      ((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.leftSingularVector i := by
  let s : 𝕜 := (A.singularValues i : ℝ)
  let v := A.rightSingularVectorBasis i
  calc
    (A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin) (A.leftSingularVector i)
        = s⁻¹ • A.toEuclideanLin
            ((LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) v) := by
          simp [leftSingularVector, LinearMap.comp_apply, s, v]
    _ = s⁻¹ • A.toEuclideanLin (((A.singularValues i ^ 2 : ℝ) : 𝕜) • v) := by
          rw [A.adjoint_comp_self_apply_rightSingularVectorBasis i]
    _ = s⁻¹ • (((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.toEuclideanLin v) := by
          rw [map_smul]
    _ = ((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.leftSingularVector i := by
          simp [leftSingularVector, smul_smul, mul_comm, s, v]

end Matrix

end
