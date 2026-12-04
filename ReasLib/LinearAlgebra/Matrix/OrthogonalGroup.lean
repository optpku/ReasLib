/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Real.Star

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Tactic.Ring

public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import ReasLib.LinearAlgebra.Matrix.Trace

/-!
# Real orthogonal matrices

Diagonal sign matrices provide elements of the orthogonal group. The
transpose-inverse identities yield cancellation in matrix-vector products and
preservation of dot products. The module also gives formulas for the trace,
characteristic polynomial and diagonal entries of orthogonal conjugates.

Given a real singular value factorization, the two Gram products are orthogonal
conjugates of the squared singular values. Adding a scalar multiple of the
identity shifts these diagonal entries by that scalar. Further lemmas give
entrywise formulas for conjugated coordinate projectors and expand a trace of
two diagonal factors in terms of squared entries of the intervening orthogonal
matrix.
-/

@[expose] public section

universe u v

/-- The coordinatewise sign pattern of `x`, with value `1` at zero. -/
noncomputable def sign_pattern {ι : Type*} (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ if x i < 0 then -1 else 1

/-- The sign pattern has absolute value `1` in every coordinate. -/
lemma abs_sign_pattern {ι : Type*} (x : ι → ℝ) (i : ι) :
    |sign_pattern x i| = 1 := by
  -- Each coordinate of the sign pattern is either `-1` or `1`.
  by_cases hxi : x i < 0
  · simp [sign_pattern, hxi]
  · simp [sign_pattern, hxi]

/-- Multiplying the sign pattern by the absolute value recovers the
original coordinate. -/
lemma sign_pattern_mul_abs {ι : Type*} (x : ι → ℝ) (i : ι) :
    sign_pattern x i * |x i| = x i := by
  -- Split by the sign of the coordinate and simplify the absolute value accordingly.
  by_cases hxi : x i < 0
  · simp [sign_pattern, hxi, abs_of_neg hxi]
  · have hxi_nonneg : 0 ≤ x i := le_of_not_gt hxi
    simp [sign_pattern, hxi, abs_of_nonneg hxi_nonneg]

namespace Matrix

/-- A real diagonal matrix is orthogonal when each coordinate of its diagonal squares to one. -/
def diagonalOrthogonalOfSqEqOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, d i * d i = 1) : Matrix.orthogonalGroup ι ℝ := by
  refine ⟨Matrix.diagonal d, (Matrix.mem_orthogonalGroup_iff ι ℝ).2 ?_⟩
  calc
    Matrix.diagonal d * (Matrix.diagonal d)ᵀ = Matrix.diagonal d * Matrix.diagonal d := by
      simp
    _ = Matrix.diagonal (fun i ↦ d i * d i) := by
      rw [Matrix.diagonal_mul_diagonal]
    _ = 1 := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [hd]
      · simp [hij]

/-- The underlying matrix of the orthogonal diagonal construction has diagonal `d`. -/
@[simp] theorem diagonalOrthogonalOfSqEqOne_coe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, d i * d i = 1) :
    (diagonalOrthogonalOfSqEqOne d hd : Matrix ι ι ℝ) = Matrix.diagonal d := rfl

/-- Membership in the orthogonal group is equivalent to satisfying both transpose-inverse equations. -/
theorem mem_orthogonalGroup_iff_mul_transpose_eq_one_and_transpose_mul_eq_one
    {n : Type u} [Fintype n] [DecidableEq n] {R : Type v} [CommRing R] {A : Matrix n n R} :
    A ∈ Matrix.orthogonalGroup n R ↔
      A * A.transpose = 1 ∧ A.transpose * A = 1 := by
  constructor
  · intro hA
    exact ⟨(Matrix.mem_orthogonalGroup_iff n R).1 hA, (Matrix.mem_orthogonalGroup_iff' n R).1 hA⟩
  · rintro ⟨hAA, _⟩
    exact (Matrix.mem_orthogonalGroup_iff n R).2 hAA

/-- The transpose of a real orthogonal matrix is orthogonal. -/
theorem transpose_mem_orthogonalGroup
    {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A ∈ Matrix.orthogonalGroup n ℝ) :
    A.transpose ∈ Matrix.orthogonalGroup n ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  simpa [Matrix.transpose_mul] using (Matrix.mem_orthogonalGroup_iff n ℝ).1 hA

open scoped BigOperators Matrix

/-- Conjugation by a real orthogonal matrix `U` preserves the trace of any real square
matrix `A` in the form `Uᵀ * A * U`. -/
theorem trace_eq_trace_orthogonal_conj
    {n : Type u} [Fintype n] [DecidableEq n]
    (A U : Matrix n n ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) :
    Matrix.trace A = Matrix.trace (Uᵀ * A * U) := by
  have hU' : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp hU
  calc
    Matrix.trace A = Matrix.trace (A * U * Uᵀ) := by
      simp [Matrix.mul_assoc, hU']
    _ = Matrix.trace (Uᵀ * A * U) := Matrix.trace_mul_cycle A U Uᵀ

/-- The trace of an orthogonal conjugate of a real diagonal matrix is the sum
of its diagonal entries. -/
theorem trace_orthogonal_conj_diagonal
    {n : Type u} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (d : n → ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) :
    Matrix.trace (U * Matrix.diagonal d * Uᵀ) = ∑ i, d i := by
  calc
    Matrix.trace (U * Matrix.diagonal d * Uᵀ) = Matrix.trace (Matrix.diagonal d) := by
      simpa only [Matrix.transpose_transpose] using
        (trace_eq_trace_orthogonal_conj (Matrix.diagonal d) Uᵀ
          (transpose_mem_orthogonalGroup U hU)).symm
    _ = ∑ i, d i := Matrix.trace_diagonal d

/-- Squaring an orthogonal conjugate of a real diagonal matrix retains the
orthogonal basis and squares the diagonal entries. -/
theorem sq_orthogonal_conj_diagonal
    {n : Type u} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (d : n → ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) :
    (U * Matrix.diagonal d * Uᵀ) ^ 2 =
      U * Matrix.diagonal (fun i ↦ d i ^ 2) * Uᵀ := by
  have hUtU : Uᵀ * U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hU
  -- Expand the square once and cancel the orthogonal middle factor.
  calc
    (U * Matrix.diagonal d * Uᵀ) ^ 2
        = (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal d * Uᵀ) := by
            rw [pow_two]
    _ = U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ := by
          simp [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
          rw [hUtU]
          simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ d i ^ 2) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          simp only [pow_two]

/-- The Gram matrix of `V * diagonal c * Uᵀ` with `V` orthogonal is
`U * diagonal (fun i ↦ c i ^ 2) * Uᵀ`. -/
theorem transpose_mul_self_orthogonal_diagonal
    {n : Type u} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℝ} (c : n → ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ) :
    (V * Matrix.diagonal c * Uᵀ)ᵀ * (V * Matrix.diagonal c * Uᵀ) =
      U * Matrix.diagonal (fun i ↦ c i ^ 2) * Uᵀ := by
  have hVtV : Vᵀ * V = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hV
  -- Rewrite the transpose once, then cancel the orthogonal factor on the left basis.
  calc
    (V * Matrix.diagonal c * Uᵀ)ᵀ * (V * Matrix.diagonal c * Uᵀ)
        = (U * Matrix.diagonal c * Vᵀ) * (V * Matrix.diagonal c * Uᵀ) := by
            simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    _ = U * (Matrix.diagonal c * (Vᵀ * V) * Matrix.diagonal c) * Uᵀ := by
          simp [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal c * Matrix.diagonal c) * Uᵀ := by
          rw [hVtV]
          simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ c i ^ 2) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          simp only [pow_two]

/-- For an orthogonal factorization `K = U * Matrix.diagonal s * Vᵀ`, the data-space
Gramian `K * Kᵀ` has eigenvalues `s i ^ 2` in the left singular basis. -/
theorem mul_transpose_self_eq_svd_sq
    [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    K * Kᵀ = U * Matrix.diagonal (fun i => s i ^ 2) * Uᵀ := by
  have hKt : Kᵀ = V * Matrix.diagonal s * Uᵀ := by
    rw [hK]
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  simpa only [← hKt, Matrix.transpose_transpose] using
    Matrix.transpose_mul_self_orthogonal_diagonal (U := U) (V := V) s hV

/-- For an orthogonal factorization `K = U * Matrix.diagonal s * Vᵀ`, the shifted
data-space Gramian has diagonal entries `s i ^ 2 + α` in the same left singular basis. -/
theorem mul_transpose_self_add_smul_one_eq_svd_shift
    [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ) (α : ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    K * Kᵀ + α • (1 : Matrix n n ℝ) =
      U * Matrix.diagonal (fun i => s i ^ 2 + α) * Uᵀ := by
  have hUUt : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp hU
  have hshift : U * Matrix.diagonal (fun _ : n ↦ α) * Uᵀ = α • (1 : Matrix n n ℝ) := by
    rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt]
  rw [Matrix.mul_transpose_self_eq_svd_sq K U V s hU hV hK, ← hshift,
    ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]

/-- For an orthogonal factorization `K = U * Matrix.diagonal s * Vᵀ`, the shifted Gramian
`Kᵀ * K + α • 1` has diagonal entries `s i ^ 2 + α` in the right singular basis `V`. -/
theorem transpose_mul_self_add_smul_one_eq_svd_shift
    [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ) (α : ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    Kᵀ * K + α • (1 : Matrix n n ℝ) =
      V * Matrix.diagonal (fun i ↦ s i ^ 2 + α) * Vᵀ := by
  have hKt : Kᵀ = V * Matrix.diagonal s * Uᵀ := by
    rw [hK]
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  simpa only [Matrix.transpose_transpose] using
    Matrix.mul_transpose_self_add_smul_one_eq_svd_shift Kᵀ V U s α hV hU hKt

/-- A square real matrix with an orthogonal factorization and positive singular values
has invertible determinant. -/
theorem isUnit_det_of_svd_pos
    [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i) :
    IsUnit K.det := by
  have hU_det : IsUnit U.det :=
    Matrix.isUnit_det_of_right_inverse ((Matrix.mem_orthogonalGroup_iff n ℝ).mp hU)
  have hV_det : IsUnit V.det :=
    Matrix.isUnit_det_of_right_inverse ((Matrix.mem_orthogonalGroup_iff n ℝ).mp hV)
  have hDiag_det : IsUnit (∏ i, s i) := by
    apply isUnit_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hs_pos i).ne')
  rw [hK, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  exact (hU_det.mul hDiag_det).mul hV_det

namespace orthogonalGroup

/-- A real orthogonal matrix acting after its transpose fixes every vector. -/
theorem mulVec_transpose_mulVec {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : Matrix.orthogonalGroup ι ℝ) (z : ι → ℝ) :
    (A : Matrix ι ι ℝ).mulVec ((A : Matrix ι ι ℝ).transpose.mulVec z) = z := by
  -- Collapse the composition to the identity matrix using orthogonality.
  rw [Matrix.mulVec_mulVec]
  have hA : (A : Matrix ι ι ℝ) * (A : Matrix ι ι ℝ).transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff ι ℝ).1 A.2
  rw [hA, Matrix.one_mulVec]

/-- The transpose of a real orthogonal matrix cancels its action on every vector. -/
theorem transpose_mulVec_mulVec {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : Matrix.orthogonalGroup ι ℝ) (x : ι → ℝ) :
    (A : Matrix ι ι ℝ).transpose.mulVec ((A : Matrix ι ι ℝ).mulVec x) = x := by
  -- Collapse the transpose-after-action composition to the identity matrix.
  rw [Matrix.mulVec_mulVec]
  have hA : (A : Matrix ι ι ℝ).transpose * (A : Matrix ι ι ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' ι ℝ).1 A.2
  rw [hA, Matrix.one_mulVec]

end orthogonalGroup

namespace unitaryGroup

/-- A real unitary matrix preserves the Euclidean dot product of two vectors. -/
theorem dotProduct_mulVec {ι : Type u} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℝ) (y z : ι → ℝ) :
    ((U : Matrix ι ι ℝ) *ᵥ y) ⬝ᵥ
        ((U : Matrix ι ι ℝ) *ᵥ z) =
      y ⬝ᵥ z := by
  have htranspose :
      ((U : Matrix ι ι ℝ)ᵀ) = star (U : Matrix ι ι ℝ) := by
    ext i j
    simp [Matrix.star_apply]
  have hGram :
      ((U : Matrix ι ι ℝ)ᵀ * (U : Matrix ι ι ℝ)) = 1 := by
    rw [htranspose]
    exact Unitary.coe_star_mul_self U
  -- Rewrite the outer dot product into the Gram matrix of the unitary matrix.
  calc
    ((U : Matrix ι ι ℝ) *ᵥ y) ⬝ᵥ
        ((U : Matrix ι ι ℝ) *ᵥ z) =
        (((U : Matrix ι ι ℝ) *ᵥ y) ᵥ*
            (U : Matrix ι ι ℝ)) ⬝ᵥ z := by
      rw [Matrix.dotProduct_mulVec]
    _ = (y ᵥ*
          (((U : Matrix ι ι ℝ)ᵀ) *
            (U : Matrix ι ι ℝ))) ⬝ᵥ z := by
      rw [Matrix.vecMul_mulVec]
    _ = (y ᵥ* (1 : Matrix ι ι ℝ)) ⬝ᵥ z := by
      rw [hGram]
    _ = y ⬝ᵥ z := by
      rw [Matrix.vecMul_one]

end unitaryGroup

end Matrix

section

open Matrix
open scoped BigOperators Matrix

noncomputable section

@[expose] public section

variable {n : ℕ}

/-- The diagonal entries of an orthogonal conjugate of a diagonal matrix
are weighted by squared entries of the orthogonal matrix. -/
lemma diagonal_conj_entry (y : Fin n → ℝ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    (((Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) = ∑ j, (Q i j)^2 * y j := by
  -- Unfold the diagonal matrix and normalize the finite sum.
  rw [mul_assoc]
  simp [Matrix.diagonal, Matrix.mul_apply]
  ring_nf

/-- Reindexing the relative orthogonal matrix by the common permutation
preserves the left orthogonality relation `QOrd QOrdᵀ = 1`. -/
lemma ordered_relative_orthogonal_left
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (σ₀ : Equiv.Perm (Fin n)) :
    let QOrd : Matrix (Fin n) (Fin n) ℝ := Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ)
    QOrd * QOrdᵀ = 1 := by
  dsimp
  -- Reindex the already-known identity `Q Qᵀ = 1` into the ordered coordinates.
  calc
    Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ) * (Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ))ᵀ
        = Matrix.reindex σ₀ σ₀ ((Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
            rw [show (Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ))ᵀ =
                Matrix.reindex σ₀ σ₀ ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) by
                  simp [Matrix.transpose_submatrix]]
            symm
            simpa using
              (Matrix.reindexLinearEquiv_mul ℝ ℝ σ₀ σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ) ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ))
    _ = Matrix.reindex σ₀ σ₀ (1 : Matrix (Fin n) (Fin n) ℝ) := by
          rw [show (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = (1 : Matrix (Fin n) (Fin n) ℝ) by
            exact (Matrix.mem_orthogonalGroup_iff (A := (Q : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 Q.2]
    _ = 1 := by
          simp

/-- Reindexing the relative orthogonal matrix by the common permutation
preserves the right orthogonality relation `QOrdᵀ QOrd = 1`. -/
lemma ordered_relative_orthogonal_right
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (σ₀ : Equiv.Perm (Fin n)) :
    let QOrd : Matrix (Fin n) (Fin n) ℝ := Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ)
    QOrdᵀ * QOrd = 1 := by
  dsimp
  -- Reindex the companion identity `Qᵀ Q = 1` into the same ordered basis.
  calc
    (Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ))ᵀ * Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ)
        = Matrix.reindex σ₀ σ₀ (((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (Q : Matrix (Fin n) (Fin n) ℝ)) := by
            rw [show (Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ))ᵀ =
                Matrix.reindex σ₀ σ₀ ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) by
                  simp [Matrix.transpose_submatrix]]
            symm
            simpa using
              (Matrix.reindexLinearEquiv_mul ℝ ℝ σ₀ σ₀ σ₀ ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) (Q : Matrix (Fin n) (Fin n) ℝ))
    _ = Matrix.reindex σ₀ σ₀ (1 : Matrix (Fin n) (Fin n) ℝ) := by
          rw [show ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (Q : Matrix (Fin n) (Fin n) ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) by
            exact (Matrix.mem_orthogonalGroup_iff' (A := (Q : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 Q.2]
    _ = 1 := by
          simp

/-- Distinct rows of a real matrix satisfying the left transpose-inverse equation have zero
Euclidean inner product. -/
lemma ordered_relative_row_inner_eq_zero
    (QOrd : Matrix (Fin n) (Fin n) ℝ) (hQOrd_left : QOrd * QOrdᵀ = 1) {i j : Fin n} (hij : i ≠ j) :
    ∑ k, QOrd i k * QOrd j k = 0 := by
  -- Read the `(i,j)` entry of `QOrd QOrdᵀ = 1`.
  have hij_entry : (QOrd * QOrdᵀ) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    exact congrFun (congrFun hQOrd_left i) j
  simpa [Matrix.mul_apply, hij] using hij_entry

/-- The ordered prefix projector obtained by conjugating a diagonal
`0/1` prefix indicator has the expected entrywise expansion against the rows of `QOrd`. -/
lemma ordered_prefix_projector_entry
    (QOrd : Matrix (Fin n) (Fin n) ℝ) (m i j : Fin n) :
    ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j) =
      ∑ k, (if k ≤ m then (1 : ℝ) else 0) * QOrd i k * QOrd j k := by
  -- Expand the conjugated diagonal projector entrywise so the prefix weights are explicit.
  simp [Matrix.mul_apply, Matrix.diagonal, mul_comm]

/-- The ordered prefix projector is symmetric in its row and column
indices. -/
lemma ordered_prefix_projector_entry_symm
    (QOrd : Matrix (Fin n) (Fin n) ℝ) (m i j : Fin n) :
    ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j) =
      ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) j i) := by
  -- The entrywise expansion is unchanged after swapping the two row factors.
  rw [ordered_prefix_projector_entry, ordered_prefix_projector_entry]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- Conjugating a real diagonal matrix by a matrix satisfying
`Q * Qᵀ = 1` preserves its characteristic polynomial. -/
lemma orthogonal_conjugate_diagonal_charpoly_eq
    (x : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q * Qᵀ = 1) :
    (Qᵀ * diagonal x * Q : Matrix (Fin n) (Fin n) ℝ).charpoly = (diagonal x : Matrix (Fin n) (Fin n) ℝ).charpoly := by
  -- Cyclically commute the factors inside the characteristic polynomial until the orthogonal
  -- cancellation `Q * Qᵀ = 1` becomes visible.
  calc
    (Qᵀ * diagonal x * Q : Matrix (Fin n) (Fin n) ℝ).charpoly = ((diagonal x * Q) * Qᵀ).charpoly := by
      rw [show Qᵀ * diagonal x * Q = Qᵀ * (diagonal x * Q) by simp [Matrix.mul_assoc]]
      simpa [Matrix.mul_assoc] using Matrix.charpoly_mul_comm Qᵀ (diagonal x * Q)
    _ = ((diagonal x) * (Q * Qᵀ)).charpoly := by
      simp [Matrix.mul_assoc]
    _ = (diagonal x : Matrix (Fin n) (Fin n) ℝ).charpoly := by
      simp [hQ]

end

end

open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {n : ℕ}

/-- The trace pairing of two orthogonally diagonalized real matrices is the sum of
the squared overlaps of their bases, weighted by the two diagonal vectors. -/
theorem Matrix.trace_mul_orthogonal_diagonal_eq_sum_overlap_sq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.orthogonalGroup ι ℝ) (v w : ι → ℝ) :
    trace (((U : Matrix ι ι ℝ) * diagonal v * (U : Matrix ι ι ℝ)ᵀ) *
        ((V : Matrix ι ι ℝ) * diagonal w * (V : Matrix ι ι ℝ)ᵀ)) =
      ∑ i, ∑ j, v i * (((U : Matrix ι ι ℝ)ᵀ * (V : Matrix ι ι ℝ)) i j) ^ (2 : ℕ) * w j := by
  let K := (U : Matrix ι ι ℝ)ᵀ * (V : Matrix ι ι ℝ)
  have hK : Kᵀ = (V : Matrix ι ι ℝ)ᵀ * (U : Matrix ι ι ℝ) := by
    simp [K, Matrix.transpose_mul]
  calc
    _ = trace ((U : Matrix ι ι ℝ) * (diagonal v * K * diagonal w * (V : Matrix ι ι ℝ)ᵀ)) := by
      simp only [K, Matrix.mul_assoc]
    _ = trace ((diagonal v * K * diagonal w * (V : Matrix ι ι ℝ)ᵀ) * (U : Matrix ι ι ℝ)) :=
      trace_mul_comm _ _
    _ = trace (diagonal v * K * diagonal w * Kᵀ) := by
      simp only [hK, Matrix.mul_assoc]
    _ = _ := trace_diagonal_mul_mul_transpose_eq_sum_sq v w K

/-- The trace pairing of two diagonal matrices in relative orthogonal coordinates equals the dot
product against the entrywise square of the orthogonal matrix. -/
lemma orthogonal_trace_reduction (x y : Fin n → ℝ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    trace (diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) =
      dotProduct x ((fun i j : Fin n => (Q i j)^2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) := by
  calc
    trace (diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ))
      = ∑ i, x i * ∑ j, (Q i j)^2 * y j := by
          rw [Matrix.trace]
          apply Finset.sum_congr rfl
          intro i hi
          change ((diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) = _
          -- The left diagonal factor contributes the scalar `x i`.
          have hmul : ((diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)).diag i) =
              x i * (((Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) := by
            rw [show (diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)).diag i
                = ((diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) by rfl]
            rw [mul_assoc]
            simp [Matrix.diagonal, Matrix.mul_apply]
            ring_nf
            simpa [mul_assoc] using
              (Finset.mul_sum Finset.univ (fun j : Fin n => (Q i j)^2 * y j) (x i)).symm
          have hmul' : ((diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) =
              x i * (((Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) := by
            simpa [Matrix.diag] using hmul
          rw [hmul', diagonal_conj_entry y Q i]
    _ = dotProduct x ((fun i j : Fin n => (Q i j)^2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) := by
          simp [Matrix.mulVec, dotProduct]


end
