/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Matrix.SingularValues
public import ReasLib.Analysis.Matrix.SpectralConjugate
public import ReasLib.LinearAlgebra.Matrix.Trace
public import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
public import ReasLib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric dilation of a rectangular matrix

The symmetric dilation has ordered spectrum given by the singular values, a central
zero block, and the reversed negated singular values.
-/

noncomputable section

@[expose] public section

open Matrix
open scoped BigOperators Matrix

variable {m n : ℕ}

/-- The block symmetric dilation of a rectangular matrix, indexed on
`Fin m ⊕ Fin n`, is the usual off-diagonal block matrix `[[0, X], [Xᵀ, 0]]`. -/
def block_symmetric_dilation (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 X Xᵀ 0

/-- The symmetric dilation of a real rectangular matrix, with the two block index sets
reindexed by `finSumFinEquiv` onto `Fin (m + n)`. -/
def symmetric_dilation (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (block_symmetric_dilation X)

/-- The block symmetric dilation is symmetric before reindexing to
`Fin (m + n)`. -/
lemma block_symmetric_dilation_isSymm (X : Matrix (Fin m) (Fin n) ℝ) :
    (block_symmetric_dilation X).IsSymm := by
  -- The off-diagonal blocks are transposes of each other and the diagonal blocks are zero.
  dsimp [block_symmetric_dilation]
  exact Matrix.IsSymm.fromBlocks (by simp) (by simp) (by simp)

/-- The `Fin (m + n)` symmetric dilation is symmetric. -/
lemma symmetric_dilation_isSymm (X : Matrix (Fin m) (Fin n) ℝ) :
    (symmetric_dilation X).IsSymm := by
  -- Symmetry is preserved by reindexing both rows and columns along the same equivalence.
  exact (block_symmetric_dilation_isSymm X).reindex finSumFinEquiv

/-- The symmetric dilation defines an element of the symmetric-matrix
space `𝕊^(m+n)`. -/
lemma symmetric_dilation_mem_symmetricMatrices (X : Matrix (Fin m) (Fin n) ℝ) :
    symmetric_dilation X ∈ symmetricMatrices (m + n) := by
  -- Membership in `symmetricMatrices` is exactly the transpose-fixed condition.
  rw [mem_symmetricMatrices_iff]
  exact symmetric_dilation_isSymm X

/-- The symmetric dilation viewed as an element of `𝕊^(m+n)`. -/
def symmetric_dilation_symmetricMatrix (X : Matrix (Fin m) (Fin n) ℝ) :
    symmetricMatrices (m + n) :=
  ⟨symmetric_dilation X, symmetric_dilation_mem_symmetricMatrices X⟩

/-- On the block index set, multiplying two symmetric dilations isolates
`X * Yᵀ` and `Xᵀ * Y` on the diagonal blocks. -/
lemma block_symmetric_dilation_mul (X Y : Matrix (Fin m) (Fin n) ℝ) :
    block_symmetric_dilation X * block_symmetric_dilation Y =
      Matrix.fromBlocks (X * Yᵀ) 0 0 (Xᵀ * Y) := by
  -- The block multiplication is explicit because the diagonal blocks are zero.
  dsimp [block_symmetric_dilation]
  simp [Matrix.fromBlocks_multiply]

/-- The trace pairing of two symmetric dilations is twice the rectangular
trace pairing `Tr(XᵀY)`. -/
lemma symmetric_dilation_trace_mul_eq_two_trace_transpose_mul
    (X Y : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (symmetric_dilation X * symmetric_dilation Y) =
      2 * Matrix.trace (Xᵀ * Y) := by
  have htraceXY : Matrix.trace (X * Yᵀ) = Matrix.trace (Xᵀ * Y) :=
    (Matrix.trace_transpose_mul X Yᵀ).symm
  calc
    Matrix.trace (symmetric_dilation X * symmetric_dilation Y)
      = Matrix.trace
          (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (block_symmetric_dilation X * block_symmetric_dilation Y)) := by
          -- Reindexing commutes with multiplication on square matrices.
          simp [symmetric_dilation]
    _ = Matrix.trace (block_symmetric_dilation X * block_symmetric_dilation Y) := by
          -- The trace is unchanged by the shared reindexing.
          exact Matrix.trace_reindex finSumFinEquiv _
    _ = Matrix.trace
          (Matrix.fromBlocks (X * Yᵀ) 0 0 (Xᵀ * Y) :
            Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) := by
          -- Compute the block product before evaluating the trace.
          rw [block_symmetric_dilation_mul]
    _ = Matrix.trace (X * Yᵀ) + Matrix.trace (Xᵀ * Y) := by
          -- The trace of a block-diagonal matrix is the sum of the traces of its diagonal blocks.
          simp [Matrix.trace, Matrix.fromBlocks]
    _ = Matrix.trace (Xᵀ * Y) + Matrix.trace (Xᵀ * Y) := by
          rw [htraceXY]
    _ = 2 * Matrix.trace (Xᵀ * Y) := by
          ring

/-- A tail position of the signed singular-value profile reflects to the
corresponding singular-value index in `Fin (min m n)`. -/
private lemma signed_singular_value_profile_tailIndex_lt (i : Fin (m + n))
    (hi : m + n - min m n ≤ i.1) :
    m + n - 1 - i.1 < min m n := by
  omega

/-- The singular-value index attached to a tail coordinate of the signed
singular-value profile. -/
def signed_singular_value_profile_tailIndex (i : Fin (m + n))
    (hi : m + n - min m n ≤ i.1) : Fin (min m n) :=
  ⟨m + n - 1 - i.1, by omega⟩

/-- The ordered signed singular-value profile attached to the symmetric
dilation of a rectangular matrix, consisting of the positive singular values, a zero middle block,
and the reversed negative singular values. -/
def signed_singular_value_profile (X : Matrix (Fin m) (Fin n) ℝ) :
    Fin (m + n) → ℝ :=
  fun i ↦
    if hhead : i.1 < min m n then
      singular_value_function X ⟨i.1, hhead⟩
    else if htail : m + n - min m n ≤ i.1 then
      -singular_value_function X (signed_singular_value_profile_tailIndex i htail)
    else
      0

/-- On the positive head block, the signed singular-value profile agrees
with the singular-value function. -/
lemma signed_singular_value_profile_head
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n))
    (hi : i.1 < min m n) :
    signed_singular_value_profile X i = singular_value_function X ⟨i.1, hi⟩ := by
  -- The head branch of the piecewise profile is exactly the singular-value list.
  simp [signed_singular_value_profile, hi]

/-- On the middle block between the positive and negative singular-value
tails, the signed singular-value profile vanishes. -/
lemma signed_singular_value_profile_middle
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n))
    (hleft : min m n ≤ i.1) (hright : i.1 < m + n - min m n) :
    signed_singular_value_profile X i = 0 := by
  have hhead : ¬ i.1 < min m n := by
    exact not_lt_of_ge hleft
  have htail : ¬ m + n - min m n ≤ i.1 := by
    exact not_le_of_gt hright
  -- Once the head and tail tests both fail, only the zero middle block remains.
  simp [signed_singular_value_profile, hhead, htail]

/-- On the negative tail block, the signed singular-value profile is the
reversed negative singular-value list. -/
lemma signed_singular_value_profile_tail
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n))
    (hi : m + n - min m n ≤ i.1) :
    signed_singular_value_profile X i =
      -singular_value_function X (signed_singular_value_profile_tailIndex i hi) := by
  have hhead : ¬ i.1 < min m n := by
    omega
  -- Past the tail cutoff, the profile is definitionally the reversed negative branch.
  simp [signed_singular_value_profile, hhead, hi]

/-- The signed singular-value profile is weakly decreasing along the
ordered dilation coordinates. -/
lemma signed_singular_value_profile_antitone
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (signed_singular_value_profile X) := by
  intro i j hij
  by_cases hi_head : i.1 < min m n
  · by_cases hj_head : j.1 < min m n
    · -- On the positive head block, the monotonicity is exactly the monotonicity of singular values.
      rw [signed_singular_value_profile_head X i hi_head,
        signed_singular_value_profile_head X j hj_head]
      exact singular_value_function_antitone X hij
    · have hj_tail_or_middle : j.1 < m + n - min m n ∨ m + n - min m n ≤ j.1 := by
        omega
      rcases hj_tail_or_middle with hj_middle | hj_tail
      · -- The head block is nonnegative and dominates the zero middle block.
        rw [signed_singular_value_profile_head X i hi_head,
          signed_singular_value_profile_middle X j (by omega) hj_middle]
        exact singular_value_function_nonneg X ⟨i.1, hi_head⟩
      · -- The head block is nonnegative and the tail block is nonpositive.
        rw [signed_singular_value_profile_head X i hi_head,
          signed_singular_value_profile_tail X j hj_tail]
        have hσi : 0 ≤ singular_value_function X ⟨i.1, hi_head⟩ :=
          singular_value_function_nonneg X ⟨i.1, hi_head⟩
        have hσ : 0 ≤ singular_value_function X (signed_singular_value_profile_tailIndex j hj_tail) :=
          singular_value_function_nonneg X (signed_singular_value_profile_tailIndex j hj_tail)
        linarith
  · have hi_not_head : min m n ≤ i.1 := by
      omega
    by_cases hi_tail : m + n - min m n ≤ i.1
    · have hj_tail : m + n - min m n ≤ j.1 := by
        omega
      -- On the negative tail block, reversing the index order turns antitonicity back into the
      -- singular-value antitonicity.
      rw [signed_singular_value_profile_tail X i hi_tail,
        signed_singular_value_profile_tail X j hj_tail]
      have htail_nat : m + n - 1 - j.1 ≤ m + n - 1 - i.1 := by
        omega
      have htail :
          (signed_singular_value_profile_tailIndex j hj_tail : ℕ) ≤
            (signed_singular_value_profile_tailIndex i hi_tail : ℕ) := by
        simpa [signed_singular_value_profile_tailIndex] using htail_nat
      have hσ :
          singular_value_function X (signed_singular_value_profile_tailIndex j hj_tail) ≥
            singular_value_function X (signed_singular_value_profile_tailIndex i hi_tail) :=
        singular_value_function_antitone X htail
      linarith
    · have hi_middle : i.1 < m + n - min m n := by
        omega
      have hj_tail_or_middle : j.1 < m + n - min m n ∨ m + n - min m n ≤ j.1 := by
        omega
      rcases hj_tail_or_middle with hj_middle | hj_tail
      · -- The whole middle block is identically zero.
        rw [signed_singular_value_profile_middle X i hi_not_head hi_middle,
          signed_singular_value_profile_middle X j (by omega) hj_middle]
      · -- The zero middle block dominates the negative tail block.
        rw [signed_singular_value_profile_middle X i hi_not_head hi_middle,
          signed_singular_value_profile_tail X j hj_tail]
        have hσ : 0 ≤ singular_value_function X (signed_singular_value_profile_tailIndex j hj_tail) :=
          singular_value_function_nonneg X (signed_singular_value_profile_tailIndex j hj_tail)
        linarith

/-- The block-sign involution `diag(I,-I)` on `Fin m ⊕ Fin n`. -/
private def block_sign_sumMatrix :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (1 : Matrix (Fin m) (Fin m) ℝ) 0 0
    (- (1 : Matrix (Fin n) (Fin n) ℝ))

/-- The block-sign involution reindexed to the `Fin (m + n)` dilation
coordinates. -/
private def block_sign_matrix :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv block_sign_sumMatrix

/-- Conjugating the block symmetric dilation by `diag(I,-I)` flips its
sign. -/
private lemma block_sign_conjugate_block_symmetric_dilation_eq_neg
    (X : Matrix (Fin m) (Fin n) ℝ) :
    block_sign_sumMatrix * block_symmetric_dilation X * block_sign_sumMatrixᵀ =
      - block_symmetric_dilation X := by
  -- Conjugate in sum coordinates before reindexing by `finSumFinEquiv`.
  rw [block_sign_sumMatrix, block_symmetric_dilation, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_transpose]
  suffices hmul :
      Matrix.fromBlocks 0 X (-Xᵀ) 0 *
          Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0
            (- (1 : Matrix (Fin n) (Fin n) ℝ)) =
        -Matrix.fromBlocks 0 X Xᵀ 0 by
    simpa using hmul
  -- The second block multiplication just negates the off-diagonal blocks.
  rw [Matrix.fromBlocks_multiply]
  ext i j
  cases i <;> cases j <;> simp

/-- Conjugating the `Fin (m + n)` symmetric dilation by the reindexed
block-sign involution flips its sign. -/
private lemma block_sign_conjugate_symmetric_dilation_eq_neg
    (X : Matrix (Fin m) (Fin n) ℝ) :
    block_sign_matrix * symmetric_dilation X * block_sign_matrixᵀ =
      - symmetric_dilation X := by
  -- Transport the block sign computation through the fixed `finSumFinEquiv` reindexing.
  simpa [block_sign_matrix, symmetric_dilation] using!
    congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv)
      (block_sign_conjugate_block_symmetric_dilation_eq_neg (m := m) (n := n) X)

/-- Orthogonal conjugation by a real matrix with `UᵀU = I` preserves the
characteristic polynomial. -/
private lemma orthogonal_conjugate_charpoly {k : ℕ}
    (U A : Matrix (Fin k) (Fin k) ℝ) (hU : Uᵀ * U = 1) :
    Matrix.charpoly (U * A * Uᵀ) = Matrix.charpoly A := by
  -- Move one orthogonal factor around the characteristic polynomial and cancel it.
  calc
    Matrix.charpoly (U * A * Uᵀ) = Matrix.charpoly (U * (A * Uᵀ)) := by
      simp [Matrix.mul_assoc]
    _ = Matrix.charpoly ((A * Uᵀ) * U) := by
      rw [Matrix.charpoly_mul_comm]
    _ = Matrix.charpoly (A * (Uᵀ * U)) := by
      rw [Matrix.mul_assoc]
    _ = Matrix.charpoly A := by
      rw [hU, Matrix.mul_one]

/-- Symmetric matrices with the same characteristic polynomial have the
same ordered eigenvalue function. -/
private lemma symmetric_eigenvalue_function_eq_of_charpoly_eq {k : ℕ}
    (A B : symmetricMatrices k)
    (hchar :
      Matrix.charpoly ((A : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ) =
        Matrix.charpoly ((B : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ)) :
    symmetric_eigenvalue_function A = symmetric_eigenvalue_function B := by
  have heig0 :
      A.property.isHermitian.eigenvalues₀ = B.property.isHermitian.eigenvalues₀ := by
    -- The ordered Hermitian spectrum is determined by the characteristic polynomial.
    simp_rw [← List.ofFn_inj, ← A.property.isHermitian.sort_roots_charpoly_eq_eigenvalues₀,
      ← B.property.isHermitian.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  ext i
  rw [symmetric_eigenvalue_function_apply, symmetric_eigenvalue_function_apply]
  exact congrFun heig0 (Fin.cast (Fintype.card_fin k).symm i)

/-- Orthogonal conjugation preserves the ordered eigenvalue function of a
real symmetric matrix. -/
private lemma symmetric_eigenvalue_function_eq_of_orthogonal_conjugate {k : ℕ}
    (A B : symmetricMatrices k) (U : Matrix (Fin k) (Fin k) ℝ)
    (hU : Uᵀ * U = 1)
    (hB :
      ((B : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ) =
        U * (((A : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ)) * Uᵀ) :
    symmetric_eigenvalue_function B = symmetric_eigenvalue_function A := by
  -- Reduce to the conjugacy-invariance of the characteristic polynomial.
  apply symmetric_eigenvalue_function_eq_of_charpoly_eq
  rw [hB]
  exact orthogonal_conjugate_charpoly U
    (((A : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ)) hU

/-- Reverse a finite real vector and negate each coordinate. -/
def reverse_neg {k : ℕ} (x : Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ -x i.rev

/-- Reversing an antitone finite vector and negating it preserves
antitonicity. -/
private lemma reverse_neg_antitone {k : ℕ} (x : Fin k → ℝ) (hx : Antitone x) :
    Antitone (reverse_neg x) := by
  intro i j hij
  -- Reversing flips the order, and the outer negation restores antitonicity.
  dsimp [reverse_neg]
  have hrev : j.rev ≤ i.rev := by
    simpa using Fin.rev_le_rev.mpr hij
  linarith [hx hrev]

/-- Negating a symmetric matrix reverses its ordered eigenvalue list and
changes every sign. -/
private lemma symmetric_eigenvalue_function_neg_eq_reverse_neg {k : ℕ}
    (A : symmetricMatrices k) :
    symmetric_eigenvalue_function
        ⟨-((A : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ), by
          have hA :
              (((A : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ))ᵀ =
                ((A : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ) :=
            mem_symmetricMatrices_iff.mp A.property
          simpa [mem_symmetricMatrices_iff, Matrix.IsSymm] using congrArg Neg.neg hA⟩ =
      reverse_neg (symmetric_eigenvalue_function A) := by
  obtain ⟨Q, hQ⟩ := exists_orthogonal_diagonalization_with_symmetric_eigenvalue_function A
  let z : Fin k → ℝ := reverse_neg (symmetric_eigenvalue_function A)
  let P : Matrix.orthogonalGroup (Fin k) ℝ := permutationOrthogonalMatrix Fin.revPerm
  have hz : Antitone z := reverse_neg_antitone _ (symmetric_eigenvalue_function_antitone A)
  have hdiag :
      Matrix.diagonal (fun i : Fin k ↦ -symmetric_eigenvalue_function A i) =
        ((P : Matrix.orthogonalGroup (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) *
          Matrix.diagonal z *
          (((P : Matrix.orthogonalGroup (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ)ᵀ) := by
    -- The reverse permutation turns `diag z` into the diagonal of the entrywise negatives.
    simpa [z, reverse_neg, Function.comp_def] using
      diagonal_comp_perm_eq_orthogonal_conjugate Fin.revPerm z
  have hneg :
      (-((A : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ)) =
        (((Q * P : Matrix.orthogonalGroup (Fin k) ℝ) :
            Matrix (Fin k) (Fin k) ℝ)) *
          Matrix.diagonal z *
          ((((Q * P : Matrix.orthogonalGroup (Fin k) ℝ) :
              Matrix (Fin k) (Fin k) ℝ))ᵀ) := by
    -- Rewrite `-A` by negating the diagonal and then reversing the order to make it antitone.
    calc
      -((A : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ) =
          -((Q : Matrix (Fin k) (Fin k) ℝ) *
            Matrix.diagonal (symmetric_eigenvalue_function A) *
            ((Q : Matrix (Fin k) (Fin k) ℝ)ᵀ)) := by
              rw [hQ]
      _ = (Q : Matrix (Fin k) (Fin k) ℝ) *
          (-Matrix.diagonal (symmetric_eigenvalue_function A)) *
          ((Q : Matrix (Fin k) (Fin k) ℝ)ᵀ) := by
            have hmul :
                (Q : Matrix (Fin k) (Fin k) ℝ) *
                    (-Matrix.diagonal (symmetric_eigenvalue_function A)) =
                  -((Q : Matrix (Fin k) (Fin k) ℝ) *
                    Matrix.diagonal (symmetric_eigenvalue_function A)) := by
              simpa using
                (Matrix.mul_neg (Q : Matrix (Fin k) (Fin k) ℝ)
                  (Matrix.diagonal (symmetric_eigenvalue_function A)))
            calc
              -((Q : Matrix (Fin k) (Fin k) ℝ) *
                  Matrix.diagonal (symmetric_eigenvalue_function A) *
                  ((Q : Matrix (Fin k) (Fin k) ℝ)ᵀ))
                = -((Q : Matrix (Fin k) (Fin k) ℝ) *
                    Matrix.diagonal (symmetric_eigenvalue_function A)) *
                    ((Q : Matrix (Fin k) (Fin k) ℝ)ᵀ) := by
                      simp [Matrix.mul_assoc]
              _ = ((Q : Matrix (Fin k) (Fin k) ℝ) *
                    (-Matrix.diagonal (symmetric_eigenvalue_function A))) *
                    ((Q : Matrix (Fin k) (Fin k) ℝ)ᵀ) := by
                      rw [← hmul]
              _ = (Q : Matrix (Fin k) (Fin k) ℝ) *
                    (-Matrix.diagonal (symmetric_eigenvalue_function A)) *
                    ((Q : Matrix (Fin k) (Fin k) ℝ)ᵀ) := by
                      simp [Matrix.mul_assoc]
      _ = (Q : Matrix (Fin k) (Fin k) ℝ) *
          Matrix.diagonal (fun i : Fin k ↦ -symmetric_eigenvalue_function A i) *
          ((Q : Matrix (Fin k) (Fin k) ℝ)ᵀ) := by
            simp
      _ = (Q : Matrix (Fin k) (Fin k) ℝ) *
          ((((P : Matrix.orthogonalGroup (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) *
              Matrix.diagonal z *
              (((P : Matrix.orthogonalGroup (Fin k) ℝ) :
                  Matrix (Fin k) (Fin k) ℝ)ᵀ))) *
          ((Q : Matrix (Fin k) (Fin k) ℝ)ᵀ) := by
            rw [hdiag]
      _ = (((Q * P : Matrix.orthogonalGroup (Fin k) ℝ) :
            Matrix (Fin k) (Fin k) ℝ)) *
          Matrix.diagonal z *
          ((((Q * P : Matrix.orthogonalGroup (Fin k) ℝ) :
              Matrix (Fin k) (Fin k) ℝ))ᵀ) := by
            simp [Matrix.mul_assoc, Matrix.transpose_mul]
  -- The negated matrix is an orthogonal conjugate of the antitone diagonal `z`.
  have hneg' :
      (-((A : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ)) =
        (Q : Matrix (Fin k) (Fin k) ℝ) *
          (P : Matrix (Fin k) (Fin k) ℝ) *
          Matrix.diagonal z *
          (((P : Matrix (Fin k) (Fin k) ℝ)ᵀ) * ((Q : Matrix (Fin k) (Fin k) ℝ)ᵀ)) := by
    simpa [Matrix.mul_assoc, Matrix.transpose_mul] using hneg
  simpa [z, hneg', Matrix.mul_assoc, Matrix.transpose_mul] using
    orthogonal_diagonal_symmetric_eigenvalue_function_eq_of_antitone (Q * P) z hz

/-- The block-sign involution is orthogonal on the dilation coordinates. -/
private lemma block_sign_matrix_transpose_mul_self :
    block_sign_matrixᵀ * block_sign_matrix =
      (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) := by
  have hsum :
      block_sign_sumMatrixᵀ * block_sign_sumMatrix =
        (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) := by
    -- The block-sign matrix is diagonal with diagonal entries `±1`.
    rw [block_sign_sumMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    ext i j <;> cases i <;> cases j <;> simpa [Matrix.one_apply]
  -- Reindexing preserves the orthogonality identity.
  simpa [block_sign_matrix] using
    congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) hsum

/-- The ordered eigenvalue list of the dilation is symmetric under
sign-reversal and index reversal. -/
lemma symmetric_dilation_spectrum_eq_reverse_neg
    (X : Matrix (Fin m) (Fin n) ℝ) :
    symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) =
      reverse_neg (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)) := by
  let A : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix X
  let negA : symmetricMatrices (m + n) :=
    ⟨-((A : symmetricMatrices (m + n)) : Matrix (Fin (m + n)) (Fin (m + n)) ℝ), by
      have hA :
          (((A : symmetricMatrices (m + n)) :
              Matrix (Fin (m + n)) (Fin (m + n)) ℝ))ᵀ =
            ((A : symmetricMatrices (m + n)) :
              Matrix (Fin (m + n)) (Fin (m + n)) ℝ) :=
        mem_symmetricMatrices_iff.mp A.property
      simpa [mem_symmetricMatrices_iff, Matrix.IsSymm] using congrArg Neg.neg hA⟩
  have hconj :
      symmetric_eigenvalue_function negA = symmetric_eigenvalue_function A := by
    -- The block-sign involution orthogonally conjugates the dilation to its negative.
    apply symmetric_eigenvalue_function_eq_of_orthogonal_conjugate A negA block_sign_matrix
      block_sign_matrix_transpose_mul_self
    simpa [A, negA] using!
      (block_sign_conjugate_symmetric_dilation_eq_neg (m := m) (n := n) X).symm
  -- Compare the direct description of the negated ordered spectrum with the block-sign conjugacy.
  calc
    symmetric_eigenvalue_function A = symmetric_eigenvalue_function negA := hconj.symm
    _ = reverse_neg (symmetric_eigenvalue_function A) :=
      symmetric_eigenvalue_function_neg_eq_reverse_neg A

/-- The square trace of the symmetric dilation is the self-dot-product of
its ordered eigenvalue vector. -/
private lemma symmetric_dilation_trace_mul_self_eq_dotProduct_spectrum
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (symmetric_dilation X * symmetric_dilation X) =
      dotProduct
        (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X))
        (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)) := by
  let A : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix X
  obtain ⟨Q, hQ⟩ :=
    exists_orthogonal_diagonalization_with_symmetric_eigenvalue_function
      A
  have hleft :
      Matrix.trace (symmetric_dilation X * symmetric_dilation X) =
        Matrix.trace
          (((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
              Matrix.diagonal (symmetric_eigenvalue_function A) *
              ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) *
            ((A : symmetricMatrices (m + n)) :
              Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) := by
    simpa [A] using!
      congrArg
        (fun M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ ↦
          Matrix.trace
            (M * ((A : symmetricMatrices (m + n)) :
              Matrix (Fin (m + n)) (Fin (m + n)) ℝ))) hQ
  -- Diagonalize the dilation in its ordered eigenbasis and then read off the trace pairing.
  exact hleft.trans <| by
    simpa using
    trace_orthogonal_diagonal_mul_eq_dotProduct_symmetric_eigenvalue_function
      Q A hQ (symmetric_eigenvalue_function A)

/-- The self-dot-product of the ordered dilation spectrum is exactly twice
the self-dot-product of the singular-value vector. -/
lemma symmetric_dilation_dotProduct_spectrum_eq_two_dotProduct_singular_values
    (X : Matrix (Fin m) (Fin n) ℝ) :
    dotProduct
        (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X))
        (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)) =
      2 * dotProduct (singular_value_function X) (singular_value_function X) := by
  -- Rewrite the dilation square trace on both the spectral side and the singular-value side.
  calc
    dotProduct
        (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X))
        (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X))
      = Matrix.trace (symmetric_dilation X * symmetric_dilation X) := by
          symm
          exact symmetric_dilation_trace_mul_self_eq_dotProduct_spectrum X
    _ = 2 * Matrix.trace (Xᵀ * X) := by
          simpa using
            symmetric_dilation_trace_mul_eq_two_trace_transpose_mul (X := X) (Y := X)
    _ = 2 * dotProduct (singular_value_function X) (singular_value_function X) := by
          rw [trace_transpose_mul_eq_dotProduct_singular_value_function]

/-- Every coordinate of the positive head of the ordered dilation
spectrum is nonnegative. -/
private lemma symmetric_dilation_head_nonneg
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n)) (hi : i.1 < min m n) :
    0 ≤ symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i := by
  let x := symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)
  have hx_antitone : Antitone x := by
    -- The ordered eigenvalue coordinates are decreasing by definition.
    simpa [x] using
      symmetric_eigenvalue_function_antitone (symmetric_dilation_symmetricMatrix X)
  have hx_symm :
      x = reverse_neg x := by
    -- The block-sign involution pairs the spectrum with its negative reverse.
    simpa [x] using symmetric_dilation_spectrum_eq_reverse_neg (m := m) (n := n) X
  have hij : i ≤ i.rev := by
    -- Head indices lie before their reflected partners because `i` sits in the first `min m n`
    -- positions of the symmetric profile.
    show i.1 ≤ i.rev.1
    simp [Fin.rev]
    omega
  have hge : x i ≥ x i.rev := hx_antitone hij
  have hj :
      x i.rev = -x i := by
    -- Evaluating the reverse-neg symmetry at `i` identifies the reflected coordinate.
    have hx_symm' := congrFun hx_symm i
    simp only [reverse_neg] at hx_symm'
    linarith
  have hnonneg : 0 ≤ x i := by
    linarith
  simpa [x] using hnonneg

/-- The ordered Gram-spectrum profile of `Xᵀ X`, consisting of the
squared singular values on the leading `min m n` block and zeros afterwards. -/
def gram_square_profile (X : Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  fun j ↦
    if h : j.1 < min m n then
      singular_value_function X ⟨j.1, h⟩ ^ (2 : ℕ)
    else
      0

/-- The squared Gram-spectrum profile is weakly decreasing. -/
private lemma gram_square_profile_antitone
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (gram_square_profile X) := by
  intro i j hij
  by_cases hi : i.1 < min m n
  · by_cases hj : j.1 < min m n
    · -- On the genuine Gram-spectrum block, square the antitone singular-value comparison.
      have hσj : 0 ≤ singular_value_function X ⟨j.1, hj⟩ :=
        singular_value_function_nonneg X ⟨j.1, hj⟩
      have hle :
          singular_value_function X ⟨j.1, hj⟩ ≤
            singular_value_function X ⟨i.1, hi⟩ :=
        singular_value_function_antitone X (by simpa using hij)
      have hsquare :
          singular_value_function X ⟨j.1, hj⟩ ^ (2 : ℕ) ≤
            singular_value_function X ⟨i.1, hi⟩ ^ (2 : ℕ) :=
        pow_le_pow_left₀ hσj hle 2
      simpa [gram_square_profile, hi, hj] using hsquare
    · -- Any genuine squared singular value dominates the zero tail.
      simpa [gram_square_profile, hi, hj] using
        sq_nonneg (singular_value_function X ⟨i.1, hi⟩)
  · have hj : ¬ j.1 < min m n := by
      intro hj
      exact hi (lt_of_le_of_lt (show i.1 ≤ j.1 by simpa using hij) hj)
    -- Past the `min m n` cutoff the profile is identically zero.
    simp [gram_square_profile, hi, hj]

/-- The square of the symmetric dilation has the same characteristic
polynomial as the block Gram matrix `diag(X Xᵀ, Xᵀ X)`. -/
private lemma symmetric_dilation_square_charpoly_eq_block_charpoly
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.charpoly (symmetric_dilation X * symmetric_dilation X) =
      Matrix.charpoly (X * Xᵀ) * Matrix.charpoly (Xᵀ * X) := by
  -- Undo the fixed `finSumFinEquiv` reindexing and expose the block-diagonal square.
  calc
    Matrix.charpoly (symmetric_dilation X * symmetric_dilation X)
      = Matrix.charpoly
          (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (block_symmetric_dilation X * block_symmetric_dilation X)) := by
            simp [symmetric_dilation]
    _ = Matrix.charpoly (block_symmetric_dilation X * block_symmetric_dilation X) := by
          rw [Matrix.charpoly_reindex]
    _ = Matrix.charpoly
          (Matrix.fromBlocks (X * Xᵀ) 0 0 (Xᵀ * X) :
            Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) := by
          rw [block_symmetric_dilation_mul]
    _ = Matrix.charpoly (X * Xᵀ) * Matrix.charpoly (Xᵀ * X) := by
          simp

/-- After squaring the dilation, the characteristic polynomial is the
square of the smaller Gram characteristic polynomial times the forced zero tail from the dimension
mismatch. -/
lemma symmetric_dilation_square_charpoly_eq_small_gram_square
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.charpoly (symmetric_dilation X * symmetric_dilation X) =
      if _hmn : m ≤ n then
        Polynomial.X ^ (n - m) * (Matrix.charpoly (X * Xᵀ)) ^ 2
      else
        Polynomial.X ^ (m - n) * (Matrix.charpoly (Xᵀ * X)) ^ 2 := by
  have hbase :
      Matrix.charpoly (symmetric_dilation X * symmetric_dilation X) =
        Matrix.charpoly (X * Xᵀ) * Matrix.charpoly (Xᵀ * X) :=
    symmetric_dilation_square_charpoly_eq_block_charpoly (m := m) (n := n) X
  by_cases hmn : m ≤ n
  · -- When `m ≤ n`, the larger Gram matrix contributes exactly the zero tail `X^(n-m)`.
    simp only [hmn, dite_eq_ite, if_true]
    rw [hbase]
    have hcomm :
        Matrix.charpoly (Xᵀ * X) =
          Polynomial.X ^ (n - m) * Matrix.charpoly (X * Xᵀ) := by
      simpa using
        (Matrix.charpoly_mul_comm_of_le (A := Xᵀ) (B := X) (by simpa using hmn))
    rw [hcomm]
    ring
  · -- The `n ≤ m` case is the same argument after swapping the two Gram factors.
    simp only [hmn, dite_eq_ite, if_false]
    rw [hbase]
    have hnm : n ≤ m := le_of_not_ge hmn
    have hcomm :
        Matrix.charpoly (X * Xᵀ) =
          Polynomial.X ^ (m - n) * Matrix.charpoly (Xᵀ * X) := by
      simpa using
        (Matrix.charpoly_mul_comm_of_le (A := X) (B := Xᵀ) (by simpa using hnm))
    rw [hcomm]
    ring

/-- The Gram matrix `Xᵀ X` is symmetric, so it defines an element of
`𝕊^n`. -/
private lemma transpose_mul_self_mem_symmetricMatrices
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Xᵀ * X ∈ symmetricMatrices n := by
  -- The transpose of `Xᵀ X` is definitionally itself.
  rw [mem_symmetricMatrices_iff]
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- The Gram matrix `Xᵀ X` packaged as a symmetric matrix. -/
def transpose_mul_self_symmetricMatrix
    (X : Matrix (Fin m) (Fin n) ℝ) : symmetricMatrices n :=
  ⟨Xᵀ * X, by
    rw [mem_symmetricMatrices_iff]
    simp [Matrix.transpose_mul]⟩

/-- The ordered spectrum of the Gram matrix `Xᵀ X` is the squared
singular-value profile followed by the forced zero tail. -/
lemma transpose_mul_self_symmetric_eigenvalue_function_eq_gram_square_profile
    (X : Matrix (Fin m) (Fin n) ℝ) :
    symmetric_eigenvalue_function (transpose_mul_self_symmetricMatrix X) =
      gram_square_profile X := by
  ext i
  have hcomp :
      LinearMap.adjoint (Matrix.toEuclideanLin X) ∘ₗ Matrix.toEuclideanLin X =
        Matrix.toEuclideanLin (Xᵀ * X) := by
    -- Rewrite the Gram operator of `X.toEuclideanLin` back into matrix multiplication.
    rw [show LinearMap.adjoint (Matrix.toEuclideanLin X) = Matrix.toEuclideanLin (Xᵀ) by
      simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := X)).symm]
    ext v j
    simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.mul_assoc] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (M *ᵥ v.ofLp) j) (rfl : Xᵀ * X = Xᵀ * X)
  have hsq :
      (Matrix.toEuclideanLin X).singularValues i.1 ^ 2 =
        symmetric_eigenvalue_function (transpose_mul_self_symmetricMatrix X) i := by
    have hGramHermitian : (Xᵀ * X).IsHermitian := by
      simp [Matrix.IsHermitian, Matrix.transpose_mul, Matrix.mul_assoc]
    have hsq' :
        (Matrix.toEuclideanLin X).singularValues i.1 ^ 2 =
          ((Matrix.isSymmetric_toEuclideanLin_iff).2
            hGramHermitian).eigenvalues finrank_euclideanSpace
              (Fin.cast (Fintype.card_fin n).symm i) := by
      -- Mathlib identifies the ordered Gram spectrum with the squared singular values.
      simpa [hcomp] using
        (LinearMap.sq_singularValues_fin (T := Matrix.toEuclideanLin X)
          (hn := finrank_euclideanSpace) (i := Fin.cast (Fintype.card_fin n).symm i))
    -- Transport the Euclidean-linear-map eigenvalue coordinate back to the matrix-side spectrum.
    simpa [symmetric_eigenvalue_function_apply, transpose_mul_self_symmetricMatrix,
      Matrix.IsHermitian.eigenvalues₀] using hsq'
  by_cases hi : i.1 < min m n
  · have hs :
        (Matrix.toEuclideanLin X).singularValues i.1 =
          singular_value_function X ⟨i.1, hi⟩ := by
      rw [singular_value_function_apply]
    have hsquare :
        (singular_value_function X ⟨i.1, hi⟩) ^ (2 : ℕ) =
          symmetric_eigenvalue_function (transpose_mul_self_symmetricMatrix X) i := by
      calc
        (singular_value_function X ⟨i.1, hi⟩) ^ (2 : ℕ)
          = (Matrix.toEuclideanLin X).singularValues i.1 ^ (2 : ℕ) := by rw [hs.symm]
        _ = symmetric_eigenvalue_function (transpose_mul_self_symmetricMatrix X) i := hsq
    -- On the leading `min m n` block, the Gram eigenvalues are exactly the squared singular values.
    simpa [gram_square_profile, hi] using hsquare.symm
  · have htail : (Matrix.toEuclideanLin X).singularValues i.1 = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
      have hrange_le : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin X)) ≤ m := by
        simpa using (Submodule.finrank_le (LinearMap.range (Matrix.toEuclideanLin X)))
      exact le_trans hrange_le (by omega)
    -- Past the `min m n` cutoff, the remaining Gram spectrum is forced to be zero.
    have hz :
        symmetric_eigenvalue_function (transpose_mul_self_symmetricMatrix X) i = 0 := by
      rw [← hsq, htail]
      norm_num
    simpa [gram_square_profile, hi] using hz

/-- The ordered square-spectrum profile of the symmetric dilation,
obtained by duplicating each squared singular value and appending the zero tail forced by the
dimension mismatch. -/
def symmetric_dilation_square_profile
    (X : Matrix (Fin m) (Fin n) ℝ) : Fin (m + n) → ℝ :=
  fun j ↦
    if h : j.1 < 2 * min m n then
      (singular_value_function X ⟨j.1 / 2, by
        omega⟩) ^ (2 : ℕ)
    else
      0

/-- The duplicated square-spectrum profile of the symmetric dilation is
weakly decreasing. -/
private lemma symmetric_dilation_square_profile_antitone
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (symmetric_dilation_square_profile X) := by
  intro i j hij
  have hij_nat : i.1 ≤ j.1 := by
    exact hij
  by_cases hj : j.1 < 2 * min m n
  · have hi : i.1 < 2 * min m n := by
      exact lt_of_le_of_lt hij_nat hj
    have hdiv : i.1 / 2 ≤ j.1 / 2 :=
      Nat.div_le_div_right hij_nat
    have hσj : 0 ≤ singular_value_function X ⟨j.1 / 2, by omega⟩ :=
      singular_value_function_nonneg X ⟨j.1 / 2, by omega⟩
    have hσle :
        singular_value_function X ⟨j.1 / 2, by omega⟩ ≤
          singular_value_function X ⟨i.1 / 2, by omega⟩ := by
      -- Dividing by two collapses each adjacent pair back to the same singular-value index.
      exact singular_value_function_antitone X (show i.1 / 2 ≤ j.1 / 2 from hdiv)
    have hsquare :
        (singular_value_function X ⟨j.1 / 2, by omega⟩) ^ (2 : ℕ) ≤
          (singular_value_function X ⟨i.1 / 2, by omega⟩) ^ (2 : ℕ) := by
      -- Squaring preserves order because singular values are nonnegative.
      exact pow_le_pow_left₀ hσj hσle 2
    simpa [symmetric_dilation_square_profile, hi, hj] using hsquare
  · by_cases hi : i.1 < 2 * min m n
    · have hσi : 0 ≤ singular_value_function X ⟨i.1 / 2, by omega⟩ :=
        singular_value_function_nonneg X ⟨i.1 / 2, by omega⟩
      -- The remaining head square is nonnegative, so it still dominates the zero tail.
      simpa [symmetric_dilation_square_profile, hi, hj] using
        sq_nonneg (singular_value_function X ⟨i.1 / 2, by omega⟩)
    · -- Once both indices lie past the cutoff, the duplicated square profile is identically zero.
      simp [symmetric_dilation_square_profile, hi, hj]

/-- The square of the symmetric dilation is again symmetric. -/
private lemma symmetric_dilation_square_mem_symmetricMatrices
    (X : Matrix (Fin m) (Fin n) ℝ) :
    symmetric_dilation X * symmetric_dilation X ∈ symmetricMatrices (m + n) := by
  -- The square of a symmetric matrix is symmetric because `Aᵀ = A`.
  rw [mem_symmetricMatrices_iff]
  have hsymm := symmetric_dilation_isSymm X
  simpa [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc] using congrArg (fun M ↦ M * M) hsymm

/-- The square of the symmetric dilation viewed as an element of
`𝕊^(m+n)`. -/
def symmetric_dilation_square_symmetricMatrix
    (X : Matrix (Fin m) (Fin n) ℝ) : symmetricMatrices (m + n) :=
  ⟨symmetric_dilation X * symmetric_dilation X, by
    rw [mem_symmetricMatrices_iff]
    have hsymm := symmetric_dilation_isSymm X
    simpa [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc] using
      congrArg (fun M ↦ M * M) hsymm⟩

/-- Pairing the indices `2 * i` and `2 * i + 1` in `range (2 * p)`
duplicates each factor exactly twice. -/
private lemma duplicated_range_product_eq_square_product
    {α : Type*} [CommMonoid α] (p : ℕ) (f : ℕ → α) :
    Finset.prod (Finset.range (2 * p)) (fun j ↦ f (j / 2)) =
      Finset.prod (Finset.range p) (fun i ↦ (f i) ^ 2) := by
  induction p with
  | zero =>
      -- The empty duplicated range contributes no factors.
      simp
  | succ p ih =>
      -- Peel off the two new indices `2 * p` and `2 * p + 1`; both divide back to `p`.
      have heven : (2 * p) / 2 = p := by
        omega
      have hodd : (2 * p + 1) / 2 = p := by
        omega
      calc
        Finset.prod (Finset.range (2 * (p + 1))) (fun j ↦ f (j / 2))
          = Finset.prod (Finset.range (2 * p)) (fun j ↦ f (j / 2)) *
              f ((2 * p) / 2) * f ((2 * p + 1) / 2) := by
              rw [show 2 * (p + 1) = 2 * p + 1 + 1 by omega, Finset.prod_range_succ,
                Finset.prod_range_succ]
        _ = Finset.prod (Finset.range p) (fun i ↦ (f i) ^ 2) * f p * f p := by
              rw [ih, heven, hodd]
        _ = Finset.prod (Finset.range p) (fun i ↦ (f i) ^ 2) * (f p) ^ 2 := by
              simp [pow_two, mul_assoc]
        _ = Finset.prod (Finset.range (p + 1)) (fun i ↦ (f i) ^ 2) := by
              rw [Finset.prod_range_succ]

/-- The diagonal matrix attached to the duplicated square-spectrum profile
has the expected factorized characteristic polynomial. -/
private lemma symmetric_dilation_square_profile_charpoly
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.charpoly (Matrix.diagonal (symmetric_dilation_square_profile X)) =
      Polynomial.X ^ (m + n - 2 * min m n) *
        ∏ i : Fin (min m n),
          (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) ^ 2 := by
  let p : ℕ := min m n
  let f : ℕ → Polynomial ℝ := fun j ↦
    if hj : j < m + n then
      Polynomial.X - Polynomial.C (symmetric_dilation_square_profile X ⟨j, hj⟩)
    else
      1
  have hp : 2 * p ≤ m + n := by
    omega
  have hprod :
      Matrix.charpoly (Matrix.diagonal (symmetric_dilation_square_profile X)) =
        Finset.prod (Finset.range (m + n)) f := by
    -- Rewrite the diagonal characteristic polynomial in the natural `range (m + n)` indexing.
    calc
      Matrix.charpoly (Matrix.diagonal (symmetric_dilation_square_profile X))
        = ∏ i : Fin (m + n),
            (Polynomial.X - Polynomial.C (symmetric_dilation_square_profile X i)) := by
              simpa using Matrix.charpoly_diagonal (symmetric_dilation_square_profile X)
      _ = ∏ i : Fin (m + n), f i := by
            simp [f]
      _ = Finset.prod (Finset.range (m + n)) f := by
            simpa using (Fin.prod_univ_eq_prod_range f (m + n))
  have hhead :
      Finset.prod (Finset.range (2 * p)) f =
        ∏ i : Fin p,
          (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) ^ 2 := by
    -- On the leading block, `symmetric_dilation_square_profile` is exactly the duplicated squared
    -- singular-value list.
    let g : ℕ → Polynomial ℝ := fun j ↦
      if hj : j < p then
        Polynomial.X - Polynomial.C ((singular_value_function X ⟨j, hj⟩) ^ (2 : ℕ) : ℝ)
      else
        1
    have hg_range :
        Finset.prod (Finset.range p) (fun j ↦ (g j) ^ 2) =
          ∏ i : Fin p,
            (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) ^ 2 := by
      calc
        Finset.prod (Finset.range p) (fun j ↦ (g j) ^ 2)
          = ∏ i : Fin p, (g i) ^ 2 := by
              symm
              exact Fin.prod_univ_eq_prod_range (fun j ↦ (g j) ^ 2) p
        _ = ∏ i : Fin p,
              (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) ^ 2 := by
              simp [g]
    calc
      Finset.prod (Finset.range (2 * p)) f
        = Finset.prod (Finset.range (2 * p)) (fun j ↦ g (j / 2)) := by
                apply Finset.prod_congr rfl
                intro j hj
                have hjp : j < 2 * p := Finset.mem_range.mp hj
                have hjmn : j < m + n := lt_of_lt_of_le hjp hp
                have hjdiv : j / 2 < p := by
                  omega
                have hprofile :
                    symmetric_dilation_square_profile X ⟨j, hjmn⟩ =
                      (singular_value_function X ⟨j / 2, hjdiv⟩) ^ (2 : ℕ) := by
                    simp [symmetric_dilation_square_profile, hjp, p]
                simp [f, g, hjmn, hprofile, hjdiv]
      _ = ∏ i : Fin p,
            (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) ^ 2 := by
              exact (duplicated_range_product_eq_square_product (p := p) (f := g)).trans hg_range
  have htail :
      Finset.prod (Finset.Ico (2 * p) (m + n)) f =
        Polynomial.X ^ (m + n - 2 * p) := by
    -- Past the duplicated head, the square profile is zero, so each diagonal factor is `X`.
    calc
      Finset.prod (Finset.Ico (2 * p) (m + n)) f
        = Finset.prod (Finset.Ico (2 * p) (m + n)) (fun _ ↦ Polynomial.X) := by
            apply Finset.prod_congr rfl
            intro j hj
            have hjmn : j < m + n := (Finset.mem_Ico.mp hj).2
            have hjp : ¬ j < 2 * p := not_lt_of_ge (Finset.mem_Ico.mp hj).1
            have hnot : ¬ j < 2 * min m n := by
              simpa [p] using hjp
            have hprofile : symmetric_dilation_square_profile X ⟨j, hjmn⟩ = 0 := by
              simp [symmetric_dilation_square_profile, hnot]
            simp [f, hjmn, hprofile]
      _ = Polynomial.X ^ (m + n - 2 * p) := by
            simp
  -- Split the diagonal characteristic polynomial into the duplicated head and the zero tail.
  calc
    Matrix.charpoly (Matrix.diagonal (symmetric_dilation_square_profile X))
      = Finset.prod (Finset.range (2 * p)) f * Finset.prod (Finset.Ico (2 * p) (m + n)) f := by
          rw [hprod]
          exact (Finset.prod_range_mul_prod_Ico f hp).symm
    _ = (∏ i : Fin p,
          (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) ^ 2) *
          Polynomial.X ^ (m + n - 2 * p) := by
            rw [hhead, htail]
    _ = Polynomial.X ^ (m + n - 2 * p) *
          ∏ i : Fin p,
            (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) ^ 2 := by
            rw [mul_comm]
    _ = Polynomial.X ^ (m + n - 2 * min m n) *
          ∏ i : Fin (min m n),
            (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) ^ 2 := by
            simp [p]

/-- The diagonal Gram-spectrum profile has the expected characteristic
polynomial, with the zero tail contributing the forced power of `X`. -/
private lemma gram_square_profile_charpoly
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.charpoly (Matrix.diagonal (gram_square_profile X)) =
      Polynomial.X ^ (n - min m n) *
        ∏ i : Fin (min m n),
          (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) := by
  let p : ℕ := min m n
  let f : ℕ → Polynomial ℝ := fun j ↦
    if hj : j < n then
      Polynomial.X - Polynomial.C (gram_square_profile X ⟨j, hj⟩)
    else
      1
  have hp : p ≤ n := Nat.min_le_right _ _
  have hprod :
      Matrix.charpoly (Matrix.diagonal (gram_square_profile X)) =
        Finset.prod (Finset.range n) f := by
    -- Rewrite the diagonal characteristic polynomial in `range n` coordinates.
    calc
      Matrix.charpoly (Matrix.diagonal (gram_square_profile X))
        = ∏ i : Fin n,
            (Polynomial.X - Polynomial.C (gram_square_profile X i)) := by
              simpa using Matrix.charpoly_diagonal (gram_square_profile X)
      _ = ∏ i : Fin n, f i := by
            simp [f]
      _ = Finset.prod (Finset.range n) f := by
            simpa using (Fin.prod_univ_eq_prod_range f n)
  have hhead :
      Finset.prod (Finset.range p) f =
        ∏ i : Fin p,
          (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) := by
    -- On the leading block the Gram profile is exactly the squared singular-value list.
    calc
      Finset.prod (Finset.range p) f
        = ∏ i : Fin p, f i := by
            symm
            exact Fin.prod_univ_eq_prod_range f p
      _ = ∏ i : Fin p,
            (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) := by
            apply Finset.prod_congr rfl
            intro i hi
            have hi_n : (i : ℕ) < n := lt_of_lt_of_le i.2 hp
            have hi_m : (i : ℕ) < m := lt_of_lt_of_le i.2 (Nat.min_le_left _ _)
            simp [f, gram_square_profile, hi_n, hi_m]
  have htail :
      Finset.prod (Finset.Ico p n) f = Polynomial.X ^ (n - p) := by
    -- Past the `min m n` cutoff the Gram profile vanishes, so every factor is just `X`.
    calc
      Finset.prod (Finset.Ico p n) f
        = Finset.prod (Finset.Ico p n) (fun _ ↦ Polynomial.X) := by
            apply Finset.prod_congr rfl
            intro j hj
            have hjn : j < n := (Finset.mem_Ico.mp hj).2
            have hjp : ¬ j < p := not_lt_of_ge (Finset.mem_Ico.mp hj).1
            have hnot : ¬ j < min m n := by
              simpa [p] using hjp
            have hprofile : gram_square_profile X ⟨j, hjn⟩ = 0 := by
              simp [gram_square_profile, hnot]
            simp [f, hjn, hprofile]
      _ = Polynomial.X ^ (n - p) := by
            simp
  -- Split the diagonal characteristic polynomial into the nonzero head and the zero tail.
  calc
    Matrix.charpoly (Matrix.diagonal (gram_square_profile X))
      = Finset.prod (Finset.range p) f * Finset.prod (Finset.Ico p n) f := by
          rw [hprod]
          exact (Finset.prod_range_mul_prod_Ico f hp).symm
    _ = (∏ i : Fin p,
          (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ))) *
          Polynomial.X ^ (n - p) := by
            rw [hhead, htail]
    _ = Polynomial.X ^ (n - p) *
          ∏ i : Fin p,
            (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) := by
            rw [mul_comm]
    _ = Polynomial.X ^ (n - min m n) *
          ∏ i : Fin (min m n),
            (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) := by
            simp [p]

/-- Diagonalizing the Gram matrix `Xᵀ X` and rewriting its ordered
spectrum identifies its characteristic polynomial with the diagonal Gram-spectrum model. -/
private lemma transpose_mul_self_charpoly_eq_gram_square_profile_charpoly
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.charpoly (Xᵀ * X) = Matrix.charpoly (Matrix.diagonal (gram_square_profile X)) := by
  let A : symmetricMatrices n := transpose_mul_self_symmetricMatrix X
  obtain ⟨Q, hQ⟩ :=
    exists_orthogonal_diagonalization_with_symmetric_eigenvalue_function A
  have hQQ :
      ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (Q : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 Q.2
  -- Compare the Gram matrix with its ordered orthogonal diagonalization.
  calc
    Matrix.charpoly (Xᵀ * X)
      = Matrix.charpoly
          (((A : symmetricMatrices n) : Matrix (Fin n) (Fin n) ℝ)) := by
            rfl
    _ = Matrix.charpoly
          ((Q : Matrix (Fin n) (Fin n) ℝ) *
            Matrix.diagonal (symmetric_eigenvalue_function A) *
            ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by
            rw [hQ]
    _ = Matrix.charpoly (Matrix.diagonal (symmetric_eigenvalue_function A)) := by
          exact
            orthogonal_conjugate_charpoly
              (U := (Q : Matrix (Fin n) (Fin n) ℝ))
              (A := Matrix.diagonal (symmetric_eigenvalue_function A)) hQQ
    _ = Matrix.charpoly (Matrix.diagonal (gram_square_profile X)) := by
          rw [transpose_mul_self_symmetric_eigenvalue_function_eq_gram_square_profile]

/-- The ordered spectrum of the squared symmetric dilation is exactly the
duplicated squared singular-value profile. -/
lemma symmetric_dilation_square_spectrum_eq_duplicated_square_profile
    (X : Matrix (Fin m) (Fin n) ℝ) :
    symmetric_eigenvalue_function (symmetric_dilation_square_symmetricMatrix X) =
      symmetric_dilation_square_profile X := by
  let A : symmetricMatrices (m + n) := symmetric_dilation_square_symmetricMatrix X
  let D : symmetricMatrices (m + n) :=
    ⟨Matrix.diagonal (symmetric_dilation_square_profile X),
      diagonal_mem_symmetricMatrices (symmetric_dilation_square_profile X)⟩
  have hchar :
      Matrix.charpoly ((A : symmetricMatrices (m + n)) :
        Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        Matrix.charpoly ((D : symmetricMatrices (m + n)) :
          Matrix (Fin (m + n)) (Fin (m + n)) ℝ) := by
    by_cases hmn : m ≤ n
    · have hmul :
          Matrix.charpoly (Xᵀ * X) =
            Polynomial.X ^ (n - m) * Matrix.charpoly (X * Xᵀ) := by
        simpa using
          (Matrix.charpoly_mul_comm_of_le (A := Xᵀ) (B := X) (by simpa using hmn))
      have hgram :
          Matrix.charpoly (Xᵀ * X) =
            Polynomial.X ^ (n - m) *
              ∏ i : Fin (min m n),
                (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) := by
        calc
          Matrix.charpoly (Xᵀ * X)
            = Matrix.charpoly (Matrix.diagonal (gram_square_profile X)) := by
                exact transpose_mul_self_charpoly_eq_gram_square_profile_charpoly X
          _ = Polynomial.X ^ (n - min m n) *
                ∏ i : Fin (min m n),
                  (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) := by
                exact gram_square_profile_charpoly X
          _ = Polynomial.X ^ (n - m) *
                ∏ i : Fin (min m n),
                  (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) := by
                simp [Nat.min_eq_left hmn]
      have hsmall :
          Matrix.charpoly (X * Xᵀ) =
            ∏ i : Fin (min m n),
              (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) := by
        have hpow_ne :
            Polynomial.X ^ (n - m : ℕ) ≠ (0 : Polynomial ℝ) := by
          exact pow_ne_zero _ Polynomial.X_ne_zero
        have hEqMul :
            Polynomial.X ^ (n - m) * Matrix.charpoly (X * Xᵀ) =
              Polynomial.X ^ (n - m) *
                ∏ i : Fin (min m n),
                  (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) := by
          rw [← hmul, hgram]
        exact mul_left_cancel₀ hpow_ne hEqMul
      -- Rewrite the squared dilation charpoly through the smaller Gram matrix, then substitute
      -- the singular-value-square factorization obtained above.
      calc
        Matrix.charpoly ((A : symmetricMatrices (m + n)) :
            Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
          = Matrix.charpoly (symmetric_dilation X * symmetric_dilation X) := by
              rfl
        _ = Polynomial.X ^ (n - m) * (Matrix.charpoly (X * Xᵀ)) ^ 2 := by
              simpa [hmn] using symmetric_dilation_square_charpoly_eq_small_gram_square
                (m := m) (n := n) X
        _ = Polynomial.X ^ (n - m) *
              (∏ i : Fin (min m n),
                (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ))) ^ 2 := by
              rw [hsmall]
        _ = Polynomial.X ^ (n - m) *
              ∏ i : Fin (min m n),
                (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) ^ 2 := by
              rw [pow_two]
              congr 1
              calc
                (∏ i : Fin (min m n),
                    (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ))) *
                    ∏ i : Fin (min m n),
                      (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ))
                  = ∏ i : Fin (min m n),
                      ((Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) *
                        (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ))) := by
                    rw [← Finset.prod_mul_distrib]
                _ = ∏ i : Fin (min m n),
                      (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) ^ 2 := by
                    apply Finset.prod_congr rfl
                    intro i hi
                    simp [pow_two]
        _ = Matrix.charpoly ((D : symmetricMatrices (m + n)) :
              Matrix (Fin (m + n)) (Fin (m + n)) ℝ) := by
              symm
              simpa [D, Nat.min_eq_left hmn, show m + n - 2 * m = n - m by omega] using
                symmetric_dilation_square_profile_charpoly (m := m) (n := n) X
    · have hnm : n ≤ m := le_of_not_ge hmn
      have hgram :
          Matrix.charpoly (Xᵀ * X) =
            ∏ i : Fin (min m n),
              (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) := by
        calc
          Matrix.charpoly (Xᵀ * X)
            = Matrix.charpoly (Matrix.diagonal (gram_square_profile X)) := by
                exact transpose_mul_self_charpoly_eq_gram_square_profile_charpoly X
          _ = Polynomial.X ^ (n - min m n) *
                ∏ i : Fin (min m n),
                  (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) := by
                exact gram_square_profile_charpoly X
          _ = ∏ i : Fin (min m n),
                (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) := by
                simp [Nat.min_eq_right hnm]
      -- In the `n ≤ m` branch, the smaller Gram matrix is already `Xᵀ X`.
      calc
        Matrix.charpoly ((A : symmetricMatrices (m + n)) :
            Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
          = Matrix.charpoly (symmetric_dilation X * symmetric_dilation X) := by
              rfl
        _ = Polynomial.X ^ (m - n) * (Matrix.charpoly (Xᵀ * X)) ^ 2 := by
              simpa [hmn] using symmetric_dilation_square_charpoly_eq_small_gram_square
                (m := m) (n := n) X
        _ = Polynomial.X ^ (m - n) *
              (∏ i : Fin (min m n),
                (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ))) ^ 2 := by
              rw [hgram]
        _ = Polynomial.X ^ (m - n) *
              ∏ i : Fin (min m n),
                (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) ^ 2 := by
              rw [pow_two]
              congr 1
              calc
                (∏ i : Fin (min m n),
                    (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ))) *
                    ∏ i : Fin (min m n),
                      (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ))
                  = ∏ i : Fin (min m n),
                      ((Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) *
                        (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ))) := by
                    rw [← Finset.prod_mul_distrib]
                _ = ∏ i : Fin (min m n),
                      (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) ^ 2 := by
                    apply Finset.prod_congr rfl
                    intro i hi
                    simp [pow_two]
        _ = Matrix.charpoly ((D : symmetricMatrices (m + n)) :
              Matrix (Fin (m + n)) (Fin (m + n)) ℝ) := by
              symm
              simpa [D, Nat.min_eq_right hnm, show m + n - 2 * n = m - n by omega] using
                symmetric_dilation_square_profile_charpoly (m := m) (n := n) X
  have heig :
      symmetric_eigenvalue_function A = symmetric_eigenvalue_function D :=
    symmetric_eigenvalue_function_eq_of_charpoly_eq A D hchar
  -- The diagonal model already has the target ordered spectrum because the square profile is
  -- antitone.
  calc
    symmetric_eigenvalue_function A = symmetric_eigenvalue_function D := heig
    _ = symmetric_dilation_square_profile X := by
          simpa [D] using
            diagonal_symmetric_eigenvalue_function_eq_of_antitone
              (symmetric_dilation_square_profile X)
              (symmetric_dilation_square_profile_antitone X)

/-- Reverse-neg symmetry identifies each middle-strip coordinate of the
ordered dilation spectrum with the negative of its reflected partner. -/
private lemma symmetric_dilation_middle_eq_neg_rev_of_reverse_neg
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n))
    (hleft : min m n ≤ i.1) (hright : i.1 < m + n - min m n) :
    symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i =
      -symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i.rev := by
  let x := symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)
  have hx_symm : x = reverse_neg x := by
    -- The block-sign involution identifies the spectrum with its reversed negation.
    simpa [x] using symmetric_dilation_spectrum_eq_reverse_neg (m := m) (n := n) X
  -- The middle-strip assumptions are kept to document the intended range of this reflection fact.
  have hx_eval := congrFun hx_symm i
  simpa [x, reverse_neg] using hx_eval

/-- The duplicated positive-head square profile built from the ordered
dilation spectrum. -/
private def squared_dilation_head_square_profile
    (X : Matrix (Fin m) (Fin n) ℝ) : Fin (m + n) → ℝ :=
  fun j ↦
    if h : j.1 < 2 * min m n then
      (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)
        ⟨j.1 / 2, by
          omega⟩) ^ (2 : ℕ)
    else
      0

/-- The duplicated positive-head square profile built from the ordered
dilation spectrum is antitone. -/
private lemma squared_dilation_head_square_profile_antitone
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (squared_dilation_head_square_profile X) := by
  let eig := symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)
  have heig_antitone : Antitone eig := by
    -- The ordered dilation spectrum is decreasing by definition.
    simpa [eig] using
      symmetric_eigenvalue_function_antitone (symmetric_dilation_symmetricMatrix X)
  intro i j hij
  have hij_nat : i.1 ≤ j.1 := by
    exact hij
  by_cases hj : j.1 < 2 * min m n
  · have hi : i.1 < 2 * min m n := by
      exact lt_of_le_of_lt hij_nat hj
    have hdiv : i.1 / 2 ≤ j.1 / 2 := Nat.div_le_div_right hij_nat
    have hj_half_mn : j.1 / 2 < m + n := by
      omega
    have hj_half : j.1 / 2 < min m n := by
      omega
    have heig_nonneg : 0 ≤ eig ⟨j.1 / 2, hj_half_mn⟩ := by
      -- The duplicated profile only reads positive-head coordinates of the ordered dilation
      -- spectrum, so the relevant square root input is nonnegative.
      exact symmetric_dilation_head_nonneg (m := m) (n := n) X ⟨j.1 / 2, hj_half_mn⟩ hj_half
    have heig_le :
        eig ⟨j.1 / 2, hj_half_mn⟩ ≤
          eig ⟨i.1 / 2, by
            omega⟩ := by
      -- Dividing by two collapses each adjacent pair back to the same head index.
      exact heig_antitone (by simpa using hdiv)
    have hsquare :
        (eig ⟨j.1 / 2, hj_half_mn⟩) ^ (2 : ℕ) ≤
          (eig ⟨i.1 / 2, by
            omega⟩) ^ (2 : ℕ) := by
      -- Squaring preserves order on the nonnegative head of the dilation spectrum.
      exact pow_le_pow_left₀ heig_nonneg heig_le 2
    simpa [squared_dilation_head_square_profile, eig, hi, hj] using hsquare
  · by_cases hi : i.1 < 2 * min m n
    · have hi_half : i.1 / 2 < min m n := by
        omega
      have hi_half_mn : i.1 / 2 < m + n := by
        omega
      have heig_nonneg : 0 ≤ eig ⟨i.1 / 2, hi_half_mn⟩ := by
        -- The remaining head square still dominates the zero tail.
        exact symmetric_dilation_head_nonneg (m := m) (n := n) X ⟨i.1 / 2, hi_half_mn⟩ hi_half
      simpa [squared_dilation_head_square_profile, eig, hi, hj] using
        sq_nonneg (eig ⟨i.1 / 2, hi_half_mn⟩)
    · -- Once both coordinates lie past the duplicated head, the profile is identically zero.
      simp [squared_dilation_head_square_profile, hi, hj]

/-- The squared positive head of the ordered dilation spectrum, indexed
only by the active `min m n` singular-value coordinates. -/
private def dilation_head_square_profile
    (X : Matrix (Fin m) (Fin n) ℝ) : Fin (min m n) → ℝ :=
  fun i ↦
    (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)
      ⟨i.1,
        lt_of_lt_of_le i.2
          (Nat.le_trans (Nat.min_le_left m n) (Nat.le_add_right m n))⟩) ^ (2 : ℕ)

/-- The diagonal matrix built from the duplicated head-square profile has
the expected zero-tail times squared-head characteristic polynomial. -/
private lemma squared_dilation_head_square_profile_charpoly
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.charpoly (Matrix.diagonal (squared_dilation_head_square_profile X)) =
      Polynomial.X ^ (m + n - 2 * min m n) *
        (Matrix.charpoly (Matrix.diagonal (dilation_head_square_profile X))) ^ 2 := by
  let p : ℕ := min m n
  let f : ℕ → Polynomial ℝ := fun j ↦
    if hj : j < m + n then
      Polynomial.X - Polynomial.C (squared_dilation_head_square_profile X ⟨j, hj⟩)
    else
      1
  have hp : 2 * p ≤ m + n := by
    omega
  have hprod :
      Matrix.charpoly (Matrix.diagonal (squared_dilation_head_square_profile X)) =
        Finset.prod (Finset.range (m + n)) f := by
    -- Rewrite the diagonal characteristic polynomial in the natural `range (m + n)` coordinates.
    calc
      Matrix.charpoly (Matrix.diagonal (squared_dilation_head_square_profile X))
        = ∏ i : Fin (m + n),
            (Polynomial.X - Polynomial.C (squared_dilation_head_square_profile X i)) := by
              simpa using Matrix.charpoly_diagonal (squared_dilation_head_square_profile X)
      _ = ∏ i : Fin (m + n), f i := by
            simp [f]
      _ = Finset.prod (Finset.range (m + n)) f := by
            simpa using (Fin.prod_univ_eq_prod_range f (m + n))
  have hhead :
      Finset.prod (Finset.range (2 * p)) f =
        ∏ i : Fin p,
          (Polynomial.X - Polynomial.C (dilation_head_square_profile X i)) ^ 2 := by
    -- The leading duplicated block reads each head-square factor exactly twice.
    let g : ℕ → Polynomial ℝ := fun j ↦
      if hj : j < p then
        Polynomial.X - Polynomial.C (dilation_head_square_profile X ⟨j, hj⟩)
      else
        1
    have hg_range :
        Finset.prod (Finset.range p) (fun j ↦ (g j) ^ 2) =
          ∏ i : Fin p,
            (Polynomial.X - Polynomial.C (dilation_head_square_profile X i)) ^ 2 := by
      calc
        Finset.prod (Finset.range p) (fun j ↦ (g j) ^ 2)
          = ∏ i : Fin p, (g i) ^ 2 := by
              symm
              exact Fin.prod_univ_eq_prod_range (fun j ↦ (g j) ^ 2) p
        _ = ∏ i : Fin p,
              (Polynomial.X - Polynomial.C (dilation_head_square_profile X i)) ^ 2 := by
              simp [g]
    calc
      Finset.prod (Finset.range (2 * p)) f
        = Finset.prod (Finset.range (2 * p)) (fun j ↦ g (j / 2)) := by
            apply Finset.prod_congr rfl
            intro j hj
            have hjp : j < 2 * p := Finset.mem_range.mp hj
            have hjmn : j < m + n := lt_of_lt_of_le hjp hp
            have hjdiv : j / 2 < p := by
              omega
            have hprofile :
                squared_dilation_head_square_profile X ⟨j, hjmn⟩ =
                  dilation_head_square_profile X ⟨j / 2, hjdiv⟩ := by
              simp [squared_dilation_head_square_profile, dilation_head_square_profile, hjp, p]
            simp [f, g, hjmn, hprofile, hjdiv]
      _ = ∏ i : Fin p,
            (Polynomial.X - Polynomial.C (dilation_head_square_profile X i)) ^ 2 := by
            exact (duplicated_range_product_eq_square_product (p := p) (f := g)).trans hg_range
  have htail :
      Finset.prod (Finset.Ico (2 * p) (m + n)) f =
        Polynomial.X ^ (m + n - 2 * p) := by
    -- Past the duplicated head, the profile vanishes, so every diagonal factor is `X`.
    calc
      Finset.prod (Finset.Ico (2 * p) (m + n)) f
        = Finset.prod (Finset.Ico (2 * p) (m + n)) (fun _ ↦ Polynomial.X) := by
            apply Finset.prod_congr rfl
            intro j hj
            have hjmn : j < m + n := (Finset.mem_Ico.mp hj).2
            have hjp : ¬ j < 2 * p := not_lt_of_ge (Finset.mem_Ico.mp hj).1
            have hnot : ¬ j < 2 * min m n := by
              simpa [p] using hjp
            have hprofile : squared_dilation_head_square_profile X ⟨j, hjmn⟩ = 0 := by
              simp [squared_dilation_head_square_profile, hnot]
            simp [f, hjmn, hprofile]
      _ = Polynomial.X ^ (m + n - 2 * p) := by
            simp
  have hdiag_sq :
      (Matrix.charpoly (Matrix.diagonal (dilation_head_square_profile X))) ^ 2 =
        ∏ i : Fin p,
          (Polynomial.X - Polynomial.C (dilation_head_square_profile X i : ℝ)) ^ 2 := by
    -- Squaring the diagonal characteristic polynomial squares each head factor pointwise.
    rw [Matrix.charpoly_diagonal, pow_two]
    calc
      (∏ i : Fin p, (Polynomial.X - Polynomial.C (dilation_head_square_profile X i : ℝ))) *
          ∏ i : Fin p, (Polynomial.X - Polynomial.C (dilation_head_square_profile X i : ℝ))
        = ∏ i : Fin p,
            ((Polynomial.X - Polynomial.C (dilation_head_square_profile X i : ℝ)) *
              (Polynomial.X - Polynomial.C (dilation_head_square_profile X i : ℝ))) := by
              rw [← Finset.prod_mul_distrib]
      _ = ∏ i : Fin p,
            (Polynomial.X - Polynomial.C (dilation_head_square_profile X i : ℝ)) ^ 2 := by
            apply Finset.prod_congr rfl
            intro i hi
            simp [pow_two]
  -- Split the diagonal characteristic polynomial into the duplicated head block and the forced
  -- zero tail, then rewrite the duplicated head product as a squared diagonal charpoly.
  calc
    Matrix.charpoly (Matrix.diagonal (squared_dilation_head_square_profile X))
      = Finset.prod (Finset.range (2 * p)) f * Finset.prod (Finset.Ico (2 * p) (m + n)) f := by
          rw [hprod]
          exact (Finset.prod_range_mul_prod_Ico f hp).symm
    _ = (∏ i : Fin p,
          (Polynomial.X - Polynomial.C (dilation_head_square_profile X i)) ^ 2) *
          Polynomial.X ^ (m + n - 2 * p) := by
            rw [hhead, htail]
    _ = Polynomial.X ^ (m + n - 2 * p) *
          ∏ i : Fin p,
            (Polynomial.X - Polynomial.C (dilation_head_square_profile X i)) ^ 2 := by
            rw [mul_comm]
    _ = Polynomial.X ^ (m + n - 2 * p) *
          (Matrix.charpoly (Matrix.diagonal (dilation_head_square_profile X))) ^ 2 := by
            rw [hdiag_sq]
    _ = Polynomial.X ^ (m + n - 2 * min m n) *
          (Matrix.charpoly (Matrix.diagonal (dilation_head_square_profile X))) ^ 2 := by
            simp [p]

/-- Squaring an ordered orthogonal diagonalization of the symmetric
dilation turns the squared dilation into the diagonal matrix of the squared ordered spectrum, so
the two matrices have the same characteristic polynomial. -/
private lemma symmetric_dilation_square_charpoly_eq_squared_ordered_diagonal
    (X : Matrix (Fin m) (Fin n) ℝ) :
    let A : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix X
    let z : Fin (m + n) → ℝ := fun i ↦ (symmetric_eigenvalue_function A i) ^ (2 : ℕ)
    Matrix.charpoly (symmetric_dilation X * symmetric_dilation X) =
      Matrix.charpoly (Matrix.diagonal z) := by
  let A : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix X
  obtain ⟨Q, hQ⟩ :=
    exists_orthogonal_diagonalization_with_symmetric_eigenvalue_function A
  have hQQ :
      ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) *
          (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ))
      (R := ℝ)).1 Q.2
  let z : Fin (m + n) → ℝ := fun i ↦ (symmetric_eigenvalue_function A i) ^ (2 : ℕ)
  have hdiag_sq :
      Matrix.diagonal (symmetric_eigenvalue_function A) *
          Matrix.diagonal (symmetric_eigenvalue_function A) =
        Matrix.diagonal z := by
    -- Squaring the ordered diagonal acts pointwise on the diagonal entries.
    simpa [z, pow_two] using
      (Matrix.diagonal_mul_diagonal
        (symmetric_eigenvalue_function A)
        (symmetric_eigenvalue_function A))
  -- Square the ordered dilation diagonalization first, then remove the orthogonal conjugation
  -- from the characteristic polynomial.
  calc
    Matrix.charpoly (symmetric_dilation X * symmetric_dilation X)
      = Matrix.charpoly
          ((((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
              Matrix.diagonal (symmetric_eigenvalue_function A) *
              ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) *
            ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
              Matrix.diagonal (symmetric_eigenvalue_function A) *
              ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)))) := by
            simpa [A] using!
              congrArg
                (fun M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ ↦ Matrix.charpoly (M * M)) hQ
    _ = Matrix.charpoly
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            Matrix.diagonal z *
            ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) := by
            congr 1
            calc
              (((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
                    Matrix.diagonal (symmetric_eigenvalue_function A) *
                    ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) *
                  ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
                    Matrix.diagonal (symmetric_eigenvalue_function A) *
                    ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)))
                  =
                  (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
                    Matrix.diagonal (symmetric_eigenvalue_function A) *
                    (((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) *
                      (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) *
                    Matrix.diagonal (symmetric_eigenvalue_function A) *
                    ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) := by
                      simp [Matrix.mul_assoc]
              _ =
                  (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
                    Matrix.diagonal (symmetric_eigenvalue_function A) *
                    Matrix.diagonal (symmetric_eigenvalue_function A) *
                    ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) := by
                      rw [hQQ]
                      simp [Matrix.mul_assoc]
              _ =
                  (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
                    Matrix.diagonal z *
                    ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) := by
                      simpa [Matrix.mul_assoc] using
                        congrArg
                          (fun M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ ↦
                            (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) * M *
                              ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
                          hdiag_sq
    _ = Matrix.charpoly (Matrix.diagonal z) := by
          exact
            orthogonal_conjugate_charpoly
              (U := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ))
              (A := Matrix.diagonal z) hQQ

/-- Orthogonal diagonalization preserves rank, so a real symmetric matrix
has the same rank as the diagonal matrix of its ordered eigenvalue function. -/
private lemma symmetric_rank_eq_diagonal_spectrum_rank {k : ℕ}
    (A : symmetricMatrices k) :
    (((A : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ)).rank =
      (Matrix.diagonal (symmetric_eigenvalue_function A)).rank := by
  obtain ⟨Q, hQ⟩ := exists_orthogonal_diagonalization_with_symmetric_eigenvalue_function A
  have hQQ_left :
      ((Q : Matrix (Fin k) (Fin k) ℝ) *
          ((Q : Matrix (Fin k) (Fin k) ℝ)ᵀ)) = 1 :=
    (Matrix.mem_orthogonalGroup_iff (A := (Q : Matrix (Fin k) (Fin k) ℝ)) (R := ℝ)).1 Q.2
  have hQQ_right :
      (((Q : Matrix (Fin k) (Fin k) ℝ)ᵀ) *
          (Q : Matrix (Fin k) (Fin k) ℝ)) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (Q : Matrix (Fin k) (Fin k) ℝ)) (R := ℝ)).1 Q.2
  have hdetQ : IsUnit ((Q : Matrix (Fin k) (Fin k) ℝ)).det :=
    Matrix.isUnit_det_of_right_inverse hQQ_left
  have hdetQt : IsUnit (((Q : Matrix (Fin k) (Fin k) ℝ)ᵀ)).det :=
    Matrix.isUnit_det_of_left_inverse hQQ_left
  -- Remove the orthogonal factors on the left and right one at a time.
  calc
    (((A : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ)).rank
      = (((Q : Matrix (Fin k) (Fin k) ℝ) *
            Matrix.diagonal (symmetric_eigenvalue_function A) *
            ((Q : Matrix (Fin k) (Fin k) ℝ)ᵀ))).rank := by
            rw [hQ]
    _ = (((Q : Matrix (Fin k) (Fin k) ℝ) *
            Matrix.diagonal (symmetric_eigenvalue_function A))).rank := by
            rw [Matrix.rank_mul_eq_left_of_isUnit_det
              (((Q : Matrix (Fin k) (Fin k) ℝ)ᵀ))
              (((Q : Matrix (Fin k) (Fin k) ℝ) *
                  Matrix.diagonal (symmetric_eigenvalue_function A)))
              hdetQt]
    _ = (Matrix.diagonal (symmetric_eigenvalue_function A)).rank := by
            rw [Matrix.rank_mul_eq_right_of_isUnit_det
              ((Q : Matrix (Fin k) (Fin k) ℝ))
              (Matrix.diagonal (symmetric_eigenvalue_function A))
              hdetQ]

/-- The square of the symmetric dilation has rank at most
`2 * min m n`, because its ordered spectrum is supported on the duplicated head block. -/
private lemma symmetric_dilation_square_rank_le_twice_min
    (X : Matrix (Fin m) (Fin n) ℝ) :
    (symmetric_dilation X * symmetric_dilation X).rank ≤ 2 * min m n := by
  let p : ℕ := min m n
  let y : Fin (m + n) → ℝ := symmetric_dilation_square_profile X
  have hrank_diag :
      (symmetric_dilation X * symmetric_dilation X).rank =
        (Matrix.diagonal y).rank := by
    -- Read the squared dilation through its ordered orthogonal diagonalization.
    calc
      (symmetric_dilation X * symmetric_dilation X).rank
        = (Matrix.diagonal
            (symmetric_eigenvalue_function (symmetric_dilation_square_symmetricMatrix X))).rank := by
              simpa using!
                symmetric_rank_eq_diagonal_spectrum_rank
                  (symmetric_dilation_square_symmetricMatrix X)
      _ = (Matrix.diagonal y).rank := by
            rw [symmetric_dilation_square_spectrum_eq_duplicated_square_profile]
  have hsupport :
      Fintype.card {i // y i ≠ 0} ≤ 2 * p := by
    let f : {i // y i ≠ 0} → Fin (2 * p) := fun i ↦
      ⟨i.1.1, by
        have hi_lt : i.1.1 < m + n := i.1.2
        by_contra hi_head
        have hnot : ¬ i.1.1 < 2 * min m n := by
          simpa [p] using hi_head
        have hzero : y i.1 = 0 := by
          simp [y, symmetric_dilation_square_profile, hnot]
        exact i.2 hzero⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      exact Fin.ext (by simpa [f] using congrArg Fin.val hab)
    simpa [f, p] using Fintype.card_le_of_injective f hf
  -- The diagonal rank is the number of its nonzero entries, and those entries occur only in the
  -- leading duplicated block.
  calc
    (symmetric_dilation X * symmetric_dilation X).rank
      = Fintype.card {i // y i ≠ 0} := by
          rw [hrank_diag, Matrix.rank_diagonal]
    _ ≤ 2 * p := hsupport

/-- Any positive eigenvalue in the middle strip of the ordered dilation
would force too many nonzero eigenvalues, contradicting the rank bound. -/
private lemma positive_middle_symmetric_dilation_rank_lower_bound
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n))
    (hleft : min m n ≤ i.1)
    (hpos : 0 < symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i) :
    2 * (i.1 + 1) ≤
      ((symmetric_dilation : Matrix (Fin m) (Fin n) ℝ →
          Matrix (Fin (m + n)) (Fin (m + n)) ℝ) X).rank := by
  let x : Fin (m + n) → ℝ := symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)
  have hx_antitone : Antitone x := by
    simpa [x] using
      symmetric_eigenvalue_function_antitone (symmetric_dilation_symmetricMatrix X)
  have hx_symm : x = reverse_neg x := by
    simpa [x] using symmetric_dilation_spectrum_eq_reverse_neg (m := m) (n := n) X
  let e : Fin (i.1 + 1) → Fin (m + n) := fun j ↦
    ⟨j.1, by
      exact lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩
  have he_le : ∀ j : Fin (i.1 + 1), e j ≤ i := by
    intro j
    exact show (e j).1 ≤ i.1 by
      exact Nat.le_of_lt_succ j.2
  have hleft_pos : ∀ j : Fin (i.1 + 1), 0 < x (e j) := by
    intro j
    have hge : x (e j) ≥ x i := hx_antitone (he_le j)
    linarith
  have hleft_nonzero : ∀ j : Fin (i.1 + 1), x (e j) ≠ 0 := by
    intro j
    linarith [hleft_pos j]
  have hright_neg : ∀ j : Fin (i.1 + 1), x (e j).rev < 0 := by
    intro j
    have hsymm_j : x (e j) = -x (e j).rev := by
      have hx_eval := congrFun hx_symm (e j)
      simpa [reverse_neg] using hx_eval
    linarith [hleft_pos j]
  have hright_nonzero : ∀ j : Fin (i.1 + 1), x (e j).rev ≠ 0 := by
    intro j
    linarith [hright_neg j]
  let f :
      Sum (Fin (i.1 + 1)) (Fin (i.1 + 1)) →
        {j // x j ≠ 0} :=
    Sum.elim
      (fun j ↦ ⟨e j, hleft_nonzero j⟩)
      (fun j ↦ ⟨(e j).rev, hright_nonzero j⟩)
  have hf : Function.Injective f := by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · have hab' : e a = e b := by
        simpa [f] using congrArg Subtype.val hab
      have hEq : a = b := by
        apply Fin.ext
        simpa [e] using congrArg Fin.val hab'
      simpa [hEq]
    · exfalso
      have heq : x (e a) = x (e b).rev := by
        simpa [f, e] using congrArg (fun t ↦ x t.1) hab
      linarith [hleft_pos a, hright_neg b]
    · exfalso
      have heq : x (e a).rev = x (e b) := by
        simpa [f, e] using congrArg (fun t ↦ x t.1) hab
      linarith [hright_neg a, hleft_pos b]
    · have hval : (e a).rev = (e b).rev := by
        simpa [f, e] using congrArg Subtype.val hab
      have hab' : e a = e b := Fin.rev_injective hval
      have hEq : a = b := by
        apply Fin.ext
        simpa [e] using congrArg Fin.val hab'
      simpa [hEq]
  have hrank_support :
      2 * (i.1 + 1) ≤ Fintype.card {j // x j ≠ 0} := by
    calc
      2 * (i.1 + 1)
        = Fintype.card (Sum (Fin (i.1 + 1)) (Fin (i.1 + 1))) := by
            simp
            omega
      _ ≤ Fintype.card {j // x j ≠ 0} := by
            exact Fintype.card_le_of_injective f hf
  -- Compare the size of the nonzero spectrum with the diagonal rank of the ordered orthogonal
  -- diagonalization.
  calc
    2 * (i.1 + 1) ≤ Fintype.card {j // x j ≠ 0} := hrank_support
    _ = (Matrix.diagonal x).rank := by
          symm
          exact Matrix.rank_diagonal x
    _ = ((symmetric_dilation : Matrix (Fin m) (Fin n) ℝ →
            Matrix (Fin (m + n)) (Fin (m + n)) ℝ) X).rank := by
          symm
          simpa [x] using!
            symmetric_rank_eq_diagonal_spectrum_rank
              (symmetric_dilation_symmetricMatrix X)

/-- The middle strip of the ordered dilation spectrum is zero by the
rank bound on the symmetric dilation. -/
private lemma symmetric_dilation_middle_eq_zero_of_rank_bound
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n))
    (hleft : min m n ≤ i.1) (hright : i.1 < m + n - min m n) :
    symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i = 0 := by
  let x : Fin (m + n) → ℝ := symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)
  have hrank_square :
      (symmetric_dilation X).rank ≤ 2 * min m n := by
    have hsymm : (symmetric_dilation X).IsSymm := symmetric_dilation_isSymm X
    calc
      (symmetric_dilation X).rank = (symmetric_dilation X * (symmetric_dilation X)ᵀ).rank := by
        symm
        simpa using Matrix.rank_self_mul_transpose (symmetric_dilation X)
      _ = (symmetric_dilation X * symmetric_dilation X).rank := by
        rw [show (symmetric_dilation X)ᵀ = symmetric_dilation X by
          exact hsymm.eq]
      _ ≤ 2 * min m n := symmetric_dilation_square_rank_le_twice_min (m := m) (n := n) X
  by_contra hxi
  have hx_symm : x = reverse_neg x := by
    simpa [x] using symmetric_dilation_spectrum_eq_reverse_neg (m := m) (n := n) X
  have hsplit : x i < 0 ∨ 0 < x i := lt_or_gt_of_ne hxi
  rcases hsplit with hneg | hpos
  · have hrev_pos : 0 < x i.rev := by
      have hx_eval := congrFun hx_symm i
      have hsymm_i : x i = -x i.rev := by
        simpa [x, reverse_neg] using hx_eval
      linarith
    have hrev_left : min m n ≤ i.rev.1 := by
      simp [Fin.rev]
      omega
    have hlarge :
        2 * (i.rev.1 + 1) ≤ (symmetric_dilation X).rank :=
      positive_middle_symmetric_dilation_rank_lower_bound
        (m := m) (n := n) X i.rev hrev_left hrev_pos
    have hstrict : 2 * min m n < 2 * (i.rev.1 + 1) := by
      simp [Fin.rev]
      omega
    omega
  · have hlarge :
        2 * (i.1 + 1) ≤ (symmetric_dilation X).rank :=
      positive_middle_symmetric_dilation_rank_lower_bound
        (m := m) (n := n) X i hleft hpos
    have hstrict : 2 * min m n < 2 * (i.1 + 1) := by
      omega
    omega

/-- Reflecting the negative tail of the squared ordered dilation spectrum
recovers exactly the positive head-square diagonal factors. -/
private lemma ordered_squared_dilation_tail_product_reflects_head_square_profile
    (X : Matrix (Fin m) (Fin n) ℝ) :
    let A : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix X
    let z : Fin (m + n) → ℝ := fun i ↦ (symmetric_eigenvalue_function A i) ^ (2 : ℕ)
    let p : ℕ := min m n
    let f : ℕ → Polynomial ℝ := fun j ↦
      if hj : j < m + n then
        Polynomial.X - Polynomial.C (z ⟨j, hj⟩)
      else
        1
    Finset.prod (Finset.Ico (m + n - p) (m + n)) f =
      Matrix.charpoly (Matrix.diagonal (dilation_head_square_profile X)) := by
  let A : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix X
  let z : Fin (m + n) → ℝ := fun i ↦ (symmetric_eigenvalue_function A i) ^ (2 : ℕ)
  let p : ℕ := min m n
  let f : ℕ → Polynomial ℝ := fun j ↦
    if hj : j < m + n then
      Polynomial.X - Polynomial.C (z ⟨j, hj⟩)
    else
      1
  let g : ℕ → Polynomial ℝ := fun j ↦
    if hj : j < p then
      Polynomial.X - Polynomial.C (dilation_head_square_profile X ⟨j, hj⟩)
    else
      1
  have hshift :
      Finset.prod (Finset.Ico (m + n - p) (m + n)) f =
        Finset.prod (Finset.range p) (fun j ↦ f (m + n - p + j)) := by
    -- Shift the tail interval down to `range p` before applying the reflection formula.
    rw [Finset.prod_Ico_eq_prod_range]
    have hrange : m + n - (m + n - p) = p := by
      simpa [p] using (show m + n - (m + n - min m n) = min m n by omega)
    rw [hrange]
  have hreflect :
      Finset.prod (Finset.range p) (fun j ↦ f (m + n - p + j)) =
        Finset.prod (Finset.range p) (fun j ↦ g (p - 1 - j)) := by
    -- Each shifted tail factor is the square of a reflected head eigenvalue, so the sign drops
    -- out and only the head-square factor remains.
    apply Finset.prod_congr rfl
    intro j hj
    have hjp : j < p := Finset.mem_range.mp hj
    have hjmn : m + n - p + j < m + n := by
      omega
    have hrev : p - 1 - j < p := by
      omega
    let tail : Fin (m + n) := ⟨m + n - p + j, hjmn⟩
    have hsymm :
        symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) tail =
          -symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) tail.rev := by
      -- Evaluate the reverse-neg symmetry at the chosen tail coordinate.
      have hx := congrFun (symmetric_dilation_spectrum_eq_reverse_neg (m := m) (n := n) X) tail
      simpa [reverse_neg] using hx
    have htail_rev :
        tail.rev = ⟨p - 1 - j, by
          omega⟩ := by
      ext
      simp [tail, p, Fin.rev]
      omega
    have hz_eq :
        z tail = dilation_head_square_profile X ⟨p - 1 - j, hrev⟩ := by
      -- After reflecting the tail index back to the head, squaring removes the minus sign.
      calc
        z tail =
            (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) tail) ^
              (2 : ℕ) := by
              rfl
        _ =
            (-symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) tail.rev) ^
              (2 : ℕ) := by
              rw [hsymm]
        _ =
            (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)
              ⟨p - 1 - j, by
                omega⟩) ^ (2 : ℕ) := by
              rw [htail_rev]
              ring
        _ = dilation_head_square_profile X ⟨p - 1 - j, hrev⟩ := by
              simp [dilation_head_square_profile]
    have hz_eq' :
        z ⟨m + n - p + j, hjmn⟩ = dilation_head_square_profile X ⟨p - 1 - j, hrev⟩ := by
      simpa [tail] using hz_eq
    rw [show f (m + n - p + j) =
        Polynomial.X - Polynomial.C (z ⟨m + n - p + j, hjmn⟩) by
          simp [f, hjmn]]
    rw [show g (p - 1 - j) =
        Polynomial.X - Polynomial.C (dilation_head_square_profile X ⟨p - 1 - j, hrev⟩) by
          simp [g, hrev]]
    rw [hz_eq']
  have hg_charpoly :
      Finset.prod (Finset.range p) g =
        Matrix.charpoly (Matrix.diagonal (dilation_head_square_profile X)) := by
    -- Reassemble the reflected head product back into the diagonal characteristic polynomial.
    calc
      Finset.prod (Finset.range p) g = ∏ i : Fin p, g i := by
            symm
            exact Fin.prod_univ_eq_prod_range g p
      _ = ∏ i : Fin p,
            (Polynomial.X - Polynomial.C (dilation_head_square_profile X i)) := by
            apply Finset.prod_congr rfl
            intro i hi
            simp [g]
      _ = Matrix.charpoly (Matrix.diagonal (dilation_head_square_profile X)) := by
            symm
            simpa using Matrix.charpoly_diagonal (dilation_head_square_profile X)
  -- Reflect the shifted tail and read the resulting product as the head diagonal charpoly.
  calc
    Finset.prod (Finset.Ico (m + n - p) (m + n)) f
      = Finset.prod (Finset.range p) (fun j ↦ f (m + n - p + j)) := hshift
    _ = Finset.prod (Finset.range p) (fun j ↦ g (p - 1 - j)) := hreflect
    _ = Finset.prod (Finset.range p) g := by
          exact Finset.prod_range_reflect g p
    _ = Matrix.charpoly (Matrix.diagonal (dilation_head_square_profile X)) := hg_charpoly

/-- The diagonal matrix of the squared ordered dilation spectrum and the duplicated head-square
diagonal model have the same characteristic polynomial. -/
private lemma squared_dilation_charpoly_eq_head_square_profile
    (X : Matrix (Fin m) (Fin n) ℝ) :
    let A : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix X
    let z : Fin (m + n) → ℝ := fun i ↦ (symmetric_eigenvalue_function A i) ^ (2 : ℕ)
    Matrix.charpoly (Matrix.diagonal z) =
      Matrix.charpoly (Matrix.diagonal (squared_dilation_head_square_profile X)) := by
  let A : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix X
  let z : Fin (m + n) → ℝ := fun i ↦ (symmetric_eigenvalue_function A i) ^ (2 : ℕ)
  let p : ℕ := min m n
  let f : ℕ → Polynomial ℝ := fun j ↦
    if hj : j < m + n then
      Polynomial.X - Polynomial.C (z ⟨j, hj⟩)
    else
      1
  have hprod :
      Matrix.charpoly (Matrix.diagonal z) =
        Finset.prod (Finset.range (m + n)) f := by
    -- Rewrite the diagonal characteristic polynomial in the natural `range (m + n)` coordinates.
    calc
      Matrix.charpoly (Matrix.diagonal z)
        = ∏ i : Fin (m + n), (Polynomial.X - Polynomial.C (z i)) := by
            simpa using Matrix.charpoly_diagonal z
      _ = ∏ i : Fin (m + n), f i := by
            simp [f]
      _ = Finset.prod (Finset.range (m + n)) f := by
            simpa using (Fin.prod_univ_eq_prod_range f (m + n))
  have hhead :
      Finset.prod (Finset.range p) f =
        Matrix.charpoly (Matrix.diagonal (dilation_head_square_profile X)) := by
    -- On the positive head block, the squared ordered spectrum is exactly the head-square profile.
    calc
      Finset.prod (Finset.range p) f = ∏ i : Fin p, f i := by
            symm
            exact Fin.prod_univ_eq_prod_range f p
      _ = ∏ i : Fin p,
            (Polynomial.X - Polynomial.C (dilation_head_square_profile X i)) := by
            apply Finset.prod_congr rfl
            intro i hi
            have himn : (i : ℕ) < m + n := by
              omega
            simp [f, z, A, dilation_head_square_profile, himn]
      _ = Matrix.charpoly (Matrix.diagonal (dilation_head_square_profile X)) := by
            symm
            simpa using Matrix.charpoly_diagonal (dilation_head_square_profile X)
  have hmiddle :
      Finset.prod (Finset.Ico p (m + n - p)) f =
        Polynomial.X ^ (m + n - 2 * p) := by
    -- The middle strip is forced to zero by the rank bound, so every factor is `Polynomial.X`.
    calc
      Finset.prod (Finset.Ico p (m + n - p)) f
        = Finset.prod (Finset.Ico p (m + n - p)) (fun _ ↦ Polynomial.X) := by
            apply Finset.prod_congr rfl
            intro j hj
            have hleft : p ≤ j := (Finset.mem_Ico.mp hj).1
            have hright : j < m + n - p := (Finset.mem_Ico.mp hj).2
            have hjmn : j < m + n := by
              omega
            have hzero :
                symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) ⟨j, hjmn⟩ =
                  0 := by
              exact symmetric_dilation_middle_eq_zero_of_rank_bound (m := m) (n := n) X ⟨j, hjmn⟩
                (by simpa [p] using hleft) (by simpa [p] using hright)
            have hz_zero : z ⟨j, hjmn⟩ = 0 := by
              simpa [z] using congrArg (fun t : ℝ ↦ t ^ (2 : ℕ)) hzero
            simp [f, hjmn, hz_zero]
      _ = Polynomial.X ^ ((m + n - p) - p) := by
            simp
      _ = Polynomial.X ^ (m + n - 2 * p) := by
            congr 1
            simpa [p] using (show (m + n - min m n) - min m n = m + n - 2 * min m n by omega)
  have htail :
      Finset.prod (Finset.Ico (m + n - p) (m + n)) f =
        Matrix.charpoly (Matrix.diagonal (dilation_head_square_profile X)) := by
    -- The tail reflects back to the same head-square factors by reverse-neg symmetry.
    simpa [A, z, p, f] using
      ordered_squared_dilation_tail_product_reflects_head_square_profile
        (m := m) (n := n) X
  have hp_tail : p ≤ m + n - p := by
    omega
  have hp_top : m + n - p ≤ m + n := by
    omega
  -- Assemble the head, middle, and reflected tail products and match the known duplicated model.
  calc
    Matrix.charpoly (Matrix.diagonal z)
      = Finset.prod (Finset.range p) f *
          Finset.prod (Finset.Ico p (m + n - p)) f *
          Finset.prod (Finset.Ico (m + n - p) (m + n)) f := by
            rw [hprod]
            calc
              Finset.prod (Finset.range (m + n)) f
                = Finset.prod (Finset.range p) f * Finset.prod (Finset.Ico p (m + n)) f := by
                    symm
                    exact Finset.prod_range_mul_prod_Ico f (by omega)
              _ = Finset.prod (Finset.range p) f *
                    (Finset.prod (Finset.Ico p (m + n - p)) f *
                      Finset.prod (Finset.Ico (m + n - p) (m + n)) f) := by
                    rw [← Finset.prod_Ico_consecutive f hp_tail hp_top]
              _ = Finset.prod (Finset.range p) f *
                    Finset.prod (Finset.Ico p (m + n - p)) f *
                    Finset.prod (Finset.Ico (m + n - p) (m + n)) f := by
                    ring
    _ = Matrix.charpoly (Matrix.diagonal (dilation_head_square_profile X)) *
          Polynomial.X ^ (m + n - 2 * p) *
          Matrix.charpoly (Matrix.diagonal (dilation_head_square_profile X)) := by
            rw [hhead, hmiddle, htail]
    _ = Polynomial.X ^ (m + n - 2 * p) *
          (Matrix.charpoly (Matrix.diagonal (dilation_head_square_profile X))) ^ 2 := by
            simp [pow_two, mul_assoc, mul_left_comm, mul_comm]
    _ = Matrix.charpoly (Matrix.diagonal (squared_dilation_head_square_profile X)) := by
            symm
            simpa [p] using squared_dilation_head_square_profile_charpoly (m := m) (n := n) X

/-- The ordered spectrum of the squared dilation is the duplicated
square profile built from the positive head of the ordered dilation spectrum. -/
private lemma squared_dilation_ordered_spectrum_eq_duplicated_head_square_profile
    (X : Matrix (Fin m) (Fin n) ℝ) :
    symmetric_eigenvalue_function (symmetric_dilation_square_symmetricMatrix X) =
      squared_dilation_head_square_profile X :=
by
  let A : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix X
  let z : Fin (m + n) → ℝ := fun i ↦ (symmetric_eigenvalue_function A i) ^ (2 : ℕ)
  have hsquare_charpoly :
      Matrix.charpoly (symmetric_dilation X * symmetric_dilation X) =
        Matrix.charpoly (Matrix.diagonal z) := by
    simpa [A, z] using
      symmetric_dilation_square_charpoly_eq_squared_ordered_diagonal
        (m := m) (n := n) X
  let D : symmetricMatrices (m + n) :=
    ⟨Matrix.diagonal (squared_dilation_head_square_profile X),
      diagonal_mem_symmetricMatrices (squared_dilation_head_square_profile X)⟩
  have hchar :
      Matrix.charpoly (symmetric_dilation X * symmetric_dilation X) =
        Matrix.charpoly ((D : symmetricMatrices (m + n)) :
          Matrix (Fin (m + n)) (Fin (m + n)) ℝ) := by
    -- First identify the squared dilation with the ordered diagonal square model, then replace
    -- that diagonal model by the duplicated head-square diagonal.
    calc
      Matrix.charpoly (symmetric_dilation X * symmetric_dilation X)
        = Matrix.charpoly (Matrix.diagonal z) := hsquare_charpoly
      _ = Matrix.charpoly (Matrix.diagonal (squared_dilation_head_square_profile X)) := by
            simpa [A, z] using
              squared_dilation_charpoly_eq_head_square_profile
                (m := m) (n := n) X
      _ = Matrix.charpoly ((D : symmetricMatrices (m + n)) :
            Matrix (Fin (m + n)) (Fin (m + n)) ℝ) := by
            rfl
  have heig :
      symmetric_eigenvalue_function (symmetric_dilation_square_symmetricMatrix X) =
        symmetric_eigenvalue_function D :=
    symmetric_eigenvalue_function_eq_of_charpoly_eq
      (symmetric_dilation_square_symmetricMatrix X) D hchar
  -- The duplicated head-square diagonal is already antitone, so its ordered spectrum is read off
  -- directly from the diagonal entries.
  calc
    symmetric_eigenvalue_function (symmetric_dilation_square_symmetricMatrix X)
      = symmetric_eigenvalue_function D := heig
    _ = squared_dilation_head_square_profile X := by
          simpa [D] using
            diagonal_symmetric_eigenvalue_function_eq_of_antitone
              (squared_dilation_head_square_profile X)
              (squared_dilation_head_square_profile_antitone X)

/-- On the head of the ordered dilation spectrum, the squared eigenvalues equal the
squared singular values of the original rectangular matrix. -/
private lemma symmetric_dilation_head_sq_eq_singular_value_sq
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (min m n)) :
    (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)
      ⟨i.1, by
        omega⟩) ^ (2 : ℕ) =
      (singular_value_function X i) ^ (2 : ℕ) := by
  let j : Fin (m + n) := ⟨2 * i.1, by
    omega⟩
  have hj_head_nat : 2 * i.1 < 2 * min m n := by
    omega
  have hj_head : j.1 < 2 * min m n := by
    simpa [j] using hj_head_nat
  have hordered :
      symmetric_eigenvalue_function (symmetric_dilation_square_symmetricMatrix X) j =
        (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)
          ⟨i.1, by
            omega⟩) ^ (2 : ℕ) := by
    -- Evaluate the ordered spectrum at the even coordinate `2 * i`.
    simpa [j, squared_dilation_head_square_profile, hj_head] using
      congrFun
        (squared_dilation_ordered_spectrum_eq_duplicated_head_square_profile
          (m := m) (n := n) X) j
  have hprofile :
      symmetric_eigenvalue_function (symmetric_dilation_square_symmetricMatrix X) j =
        (singular_value_function X i) ^ (2 : ℕ) := by
    -- At the same even coordinate, the duplicated profile gives the squared singular value.
    simpa [j, symmetric_dilation_square_profile, hj_head] using
      congrFun
        (symmetric_dilation_square_spectrum_eq_duplicated_square_profile
          (m := m) (n := n) X) j
  -- Compare the even coordinate of the ordered squared-dilation spectrum in the two available
  -- descriptions: first via the ordered dilation head, and second via the singular-value square
  -- profile.
  calc
    (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)
      ⟨i.1, by
        omega⟩) ^ (2 : ℕ)
      = symmetric_eigenvalue_function (symmetric_dilation_square_symmetricMatrix X) j := by
          exact hordered.symm
    _ = (singular_value_function X i) ^ (2 : ℕ) := by
          exact hprofile

/-- Squaring the ordered head of the dilation spectrum gives the
factorization of the squared-dilation characteristic polynomial coming from that head. -/
private lemma symmetric_dilation_square_charpoly_eq_head_square_profile
    (X : Matrix (Fin m) (Fin n) ℝ) :
    let p : ℕ := min m n
    let x : Fin p → ℝ := fun i ↦
      (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) ⟨i.1, by
        omega⟩) ^ (2 : ℕ)
    Matrix.charpoly (symmetric_dilation X * symmetric_dilation X) =
      Polynomial.X ^ (m + n - 2 * p) * (Matrix.charpoly (Matrix.diagonal x)) ^ 2 := by
  dsimp
  set x : Fin (min m n) → ℝ := fun i ↦
    (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) ⟨i.1, by
      omega⟩) ^ (2 : ℕ) with hxdef
  change
    Matrix.charpoly (symmetric_dilation X * symmetric_dilation X) =
      Polynomial.X ^ (m + n - 2 * min m n) * (Matrix.charpoly (Matrix.diagonal x)) ^ 2
  have hsquare_charpoly :
      Matrix.charpoly (symmetric_dilation X * symmetric_dilation X) =
        Polynomial.X ^ (m + n - 2 * min m n) *
          ∏ i : Fin (min m n),
            (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) ^ 2 := by
    have hdiag_charpoly :
        Matrix.charpoly (symmetric_dilation X * symmetric_dilation X) =
          Matrix.charpoly (Matrix.diagonal (symmetric_dilation_square_profile X)) := by
      let A : symmetricMatrices (m + n) := symmetric_dilation_square_symmetricMatrix X
      obtain ⟨Q, hQ⟩ :=
        exists_orthogonal_diagonalization_with_symmetric_eigenvalue_function A
      have hQQ :
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) *
              (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) = 1 :=
        (Matrix.mem_orthogonalGroup_iff' (A := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ))
          (R := ℝ)).1 Q.2
      -- Compare the squared dilation with its ordered orthogonal diagonal model.
      calc
        Matrix.charpoly (symmetric_dilation X * symmetric_dilation X)
          = Matrix.charpoly (((A : symmetricMatrices (m + n)) :
              Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) := by
                rfl
        _ = Matrix.charpoly
              ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
                Matrix.diagonal (symmetric_eigenvalue_function A) *
                ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) := by
                rw [hQ]
        _ = Matrix.charpoly (Matrix.diagonal (symmetric_eigenvalue_function A)) := by
              exact
                orthogonal_conjugate_charpoly
                  (U := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ))
                  (A := Matrix.diagonal (symmetric_eigenvalue_function A)) hQQ
        _ = Matrix.charpoly (Matrix.diagonal (symmetric_dilation_square_profile X)) := by
              rw [symmetric_dilation_square_spectrum_eq_duplicated_square_profile]
    -- Use the characteristic polynomial of the diagonal square model.
    calc
      Matrix.charpoly (symmetric_dilation X * symmetric_dilation X)
        = Matrix.charpoly (Matrix.diagonal (symmetric_dilation_square_profile X)) := hdiag_charpoly
      _ = Polynomial.X ^ (m + n - 2 * min m n) *
            ∏ i : Fin (min m n),
              (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) ^ 2 := by
            exact symmetric_dilation_square_profile_charpoly X
  have hx :
      x = fun i : Fin (min m n) ↦ (singular_value_function X i) ^ (2 : ℕ) := by
    ext i
    -- The remaining spectral input is exactly the head-square bridge.
    rw [hxdef]
    simpa using symmetric_dilation_head_sq_eq_singular_value_sq (m := m) (n := n) X i
  have hdiag_sq :
      (Matrix.charpoly (Matrix.diagonal x)) ^ 2 =
        ∏ i : Fin (min m n),
          (Polynomial.X - Polynomial.C (x i : ℝ)) ^ 2 := by
    rw [Matrix.charpoly_diagonal, pow_two]
    calc
      (∏ i : Fin (min m n), (Polynomial.X - Polynomial.C (x i : ℝ))) *
          ∏ i : Fin (min m n), (Polynomial.X - Polynomial.C (x i : ℝ))
        = ∏ i : Fin (min m n),
            ((Polynomial.X - Polynomial.C (x i : ℝ)) *
              (Polynomial.X - Polynomial.C (x i : ℝ))) := by
              rw [← Finset.prod_mul_distrib]
      _ = ∏ i : Fin (min m n),
            (Polynomial.X - Polynomial.C (x i : ℝ)) ^ 2 := by
            apply Finset.prod_congr rfl
            intro i hi
            simp [pow_two]
  -- After substituting the head-square identification, the diagonal factors are identical.
  calc
    Matrix.charpoly (symmetric_dilation X * symmetric_dilation X)
      = Polynomial.X ^ (m + n - 2 * min m n) *
          ∏ i : Fin (min m n),
            (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) ^ 2 :=
          hsquare_charpoly
    _ = Polynomial.X ^ (m + n - 2 * min m n) *
          ∏ i : Fin (min m n),
            (Polynomial.X - Polynomial.C (x i : ℝ)) ^ 2 := by
          congr 1
          apply Finset.prod_congr rfl
          intro i hi
          simp [hx]
    _ = Polynomial.X ^ (m + n - 2 * min m n) *
          (Matrix.charpoly (Matrix.diagonal x)) ^ 2 := by
          rw [hdiag_sq]

/-- Once the head-square comparison is known, the nonnegative head of the
ordered dilation spectrum agrees pointwise with the singular-value list. -/
lemma symmetric_dilation_head_eq_singular_value
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n)) (hi : i.1 < min m n) :
    symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i =
      singular_value_function X ⟨i.1, hi⟩ := by
  have hsquare :
      (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i) ^ (2 : ℕ) =
        (singular_value_function X ⟨i.1, hi⟩) ^ (2 : ℕ) := by
    simpa using
      symmetric_dilation_head_sq_eq_singular_value_sq (m := m) (n := n) X ⟨i.1, hi⟩
  have hnonneg_head :
      0 ≤ symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i :=
    symmetric_dilation_head_nonneg (m := m) (n := n) X i hi
  have hnonneg_sv : 0 ≤ singular_value_function X ⟨i.1, hi⟩ :=
    singular_value_function_nonneg X ⟨i.1, hi⟩
  -- Both sides are nonnegative, so equality of squares upgrades to equality.
  nlinarith

/-- The middle coordinates of the ordered dilation spectrum vanish,
matching the kernel block created by the size mismatch between `m` and `n`. -/
lemma symmetric_dilation_middle_eq_zero
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n))
    (hleft : min m n ≤ i.1) (hright : i.1 < m + n - min m n) :
    symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i = 0 := by
  -- The rank bound forces the middle coordinates to vanish.
  exact symmetric_dilation_middle_eq_zero_of_rank_bound (m := m) (n := n) X i hleft hright

/-- The negative tail of the ordered dilation spectrum is the reversed
negative singular-value list. -/
lemma symmetric_dilation_tail_eq_neg_singular_value
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n))
    (hi : m + n - min m n ≤ i.1) :
    symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i =
      -singular_value_function X (signed_singular_value_profile_tailIndex i hi) := by
  have hrev_head : i.rev.1 < min m n := by
    simp [Fin.rev]
    omega
  have hsymm :
      symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i =
        -symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i.rev := by
    -- Evaluate the reverse-neg symmetry at `i` to relate the tail entry to its reflected head
    -- partner.
    have hx_symm :=
      congrFun (symmetric_dilation_spectrum_eq_reverse_neg (m := m) (n := n) X) i
    simpa [reverse_neg] using hx_symm
  have hhead :
      symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i.rev =
        singular_value_function X ⟨i.rev.1, hrev_head⟩ :=
    symmetric_dilation_head_eq_singular_value (m := m) (n := n) X i.rev hrev_head
  have htailIndex :
      (⟨i.rev.1, hrev_head⟩ : Fin (min m n)) =
        signed_singular_value_profile_tailIndex i hi := by
    ext
    simp [signed_singular_value_profile_tailIndex, Fin.rev]
    omega
  -- Replace the reflected head coordinate by the corresponding singular-value index.
  calc
    symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i
      = -symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i.rev := hsymm
    _ = -singular_value_function X ⟨i.rev.1, hrev_head⟩ := by
          rw [hhead]
    _ = -singular_value_function X (signed_singular_value_profile_tailIndex i hi) := by
          rw [htailIndex]

/-- The ordered dilation spectrum agrees with the signed
singular-value profile. -/
lemma symmetric_dilation_spectrum_eq_signed_singular_value_profile
    (X : Matrix (Fin m) (Fin n) ℝ) :
    symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) =
      signed_singular_value_profile X := by
  ext i
  by_cases hhead : i.1 < min m n
  · -- On the positive head, the square-spectrum bridge and nonnegativity recover the singular
    -- values themselves.
    rw [signed_singular_value_profile_head X i hhead]
    exact symmetric_dilation_head_eq_singular_value (m := m) (n := n) X i hhead
  · have hleft : min m n ≤ i.1 := by
      omega
    by_cases htail : m + n - min m n ≤ i.1
    · -- On the tail, the reverse-neg symmetry reflects the head computation.
      rw [signed_singular_value_profile_tail X i htail]
      exact symmetric_dilation_tail_eq_neg_singular_value (m := m) (n := n) X i htail
    · have hmiddle : i.1 < m + n - min m n := by
        omega
      -- The middle coordinates of the ordered spectrum vanish.
      rw [signed_singular_value_profile_middle X i hleft hmiddle]
      exact symmetric_dilation_middle_eq_zero (m := m) (n := n) X i hleft hmiddle

/-- The signed-profile pairing is exactly twice the pairing of the
rectangular singular-value vectors. -/
private lemma dotProduct_signed_singular_profile_eq_two_dotProduct_singular_values
    (X Y : Matrix (Fin m) (Fin n) ℝ) :
    dotProduct (signed_singular_value_profile X) (signed_singular_value_profile Y) =
      2 * dotProduct (singular_value_function X) (singular_value_function Y) := by
  let p : ℕ := min m n
  let f : ℕ → ℝ := fun j ↦
    if hj : j < m + n then
      signed_singular_value_profile X ⟨j, hj⟩ * signed_singular_value_profile Y ⟨j, hj⟩
    else
      0
  let g : ℕ → ℝ := fun j ↦
    if hj : j < p then
      singular_value_function X ⟨j, hj⟩ * singular_value_function Y ⟨j, hj⟩
    else
      0
  have hp_left : p ≤ m := Nat.min_le_left _ _
  have hp_right : p ≤ n := Nat.min_le_right _ _
  have hp_tail : p ≤ m + n - p := by
    omega
  have hp_top : m + n - p ≤ m + n := by
    omega
  have hdot :
      (∑ j ∈ Finset.range p, g j) =
        dotProduct (singular_value_function X) (singular_value_function Y) := by
    -- The head block is exactly the singular-value dot product.
    calc
      (∑ j ∈ Finset.range p, g j)
        = ∑ i : Fin p, singular_value_function X i * singular_value_function Y i := by
            rw [← Fin.sum_univ_eq_sum_range]
            apply Finset.sum_congr rfl
            intro i hi
            have hi' : (i : ℕ) < p := i.2
            simp [g, hi']
      _ = dotProduct (singular_value_function X) (singular_value_function Y) := by
            rfl
  have hhead :
      (∑ j ∈ Finset.range p, f j) =
        dotProduct (singular_value_function X) (singular_value_function Y) := by
    -- On the positive head block, the signed profile agrees with the singular-value function.
    calc
      (∑ j ∈ Finset.range p, f j) = ∑ j ∈ Finset.range p, g j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjp : j < p := Finset.mem_range.mp hj
        have hjmn : j < m + n := by omega
        rw [show f j =
            signed_singular_value_profile X ⟨j, hjmn⟩ *
              signed_singular_value_profile Y ⟨j, hjmn⟩ by
              simp [f, hjmn]]
        rw [show g j =
            singular_value_function X ⟨j, hjp⟩ *
              singular_value_function Y ⟨j, hjp⟩ by
              simp [g, hjp]]
        rw [signed_singular_value_profile_head X ⟨j, hjmn⟩ (by simpa [p] using hjp),
          signed_singular_value_profile_head Y ⟨j, hjmn⟩ (by simpa [p] using hjp)]
      _ = dotProduct (singular_value_function X) (singular_value_function Y) := hdot
  have hmiddle :
      (∑ j ∈ Finset.Ico p (m + n - p), f j) = 0 := by
    -- The middle block vanishes for both signed profiles.
    apply Finset.sum_eq_zero
    intro j hj
    have hj_left : p ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_right : j < m + n - p := (Finset.mem_Ico.mp hj).2
    have hjmn : j < m + n := by omega
    simp [f, hjmn, signed_singular_value_profile_middle,
      (show min m n ≤ j by simpa [p] using hj_left), (show j < m + n - min m n by simpa [p] using hj_right)]
  have htail_shift :
      (∑ j ∈ Finset.Ico (m + n - p) (m + n), f j) =
        ∑ j ∈ Finset.range p, g (p - 1 - j) := by
    -- Shift the tail interval down to `range p`, then rewrite each reflected tail term.
    rw [Finset.sum_Ico_eq_sum_range]
    have hrange : m + n - (m + n - p) = p := by omega
    rw [hrange]
    apply Finset.sum_congr rfl
    intro j hj
    have hjp : j < p := Finset.mem_range.mp hj
    have hjmn : m + n - p + j < m + n := by omega
    have hjtail : m + n - p ≤ m + n - p + j := by omega
    have hidx :
        signed_singular_value_profile_tailIndex ⟨m + n - p + j, hjmn⟩ hjtail =
          ⟨p - 1 - j, by omega⟩ := by
      ext
      simp [signed_singular_value_profile_tailIndex]
      omega
    have hrev : p - 1 - j < p := by omega
    rw [show f (m + n - p + j) =
        signed_singular_value_profile X ⟨m + n - p + j, hjmn⟩ *
          signed_singular_value_profile Y ⟨m + n - p + j, hjmn⟩ by
          simp [f, hjmn]]
    rw [show g (p - 1 - j) =
        singular_value_function X ⟨p - 1 - j, hrev⟩ *
          singular_value_function Y ⟨p - 1 - j, hrev⟩ by
          simp [g, hrev]]
    rw [signed_singular_value_profile_tail X ⟨m + n - p + j, hjmn⟩ hjtail,
      signed_singular_value_profile_tail Y ⟨m + n - p + j, hjmn⟩ hjtail]
    have htail_product (hx hy : p - 1 - j < p) :
        -singular_value_function X ⟨p - 1 - j, hx⟩ *
            -singular_value_function Y ⟨p - 1 - j, hy⟩ =
          singular_value_function X ⟨p - 1 - j, hrev⟩ *
            singular_value_function Y ⟨p - 1 - j, hrev⟩ := by
      have hX :
          singular_value_function X ⟨p - 1 - j, hx⟩ =
            singular_value_function X ⟨p - 1 - j, hrev⟩ := by
        congr
      have hY :
          singular_value_function Y ⟨p - 1 - j, hy⟩ =
            singular_value_function Y ⟨p - 1 - j, hrev⟩ := by
        congr
      rw [hX, hY]
      ring
    have hidx' :
        signed_singular_value_profile_tailIndex ⟨m + n - p + j, hjmn⟩ hjtail =
          ⟨p - 1 - j, hrev⟩ := by
      ext
      simp [signed_singular_value_profile_tailIndex]
      omega
    rw [hidx']
    exact htail_product hrev hrev
  have htail :
      (∑ j ∈ Finset.Ico (m + n - p) (m + n), f j) =
        dotProduct (singular_value_function X) (singular_value_function Y) := by
    -- Reflecting the tail reverses the singular-value order but leaves the head sum unchanged.
    calc
      (∑ j ∈ Finset.Ico (m + n - p) (m + n), f j)
        = ∑ j ∈ Finset.range p, g (p - 1 - j) := htail_shift
      _ = ∑ j ∈ Finset.range p, g j := by
            exact Finset.sum_range_reflect g p
      _ = dotProduct (singular_value_function X) (singular_value_function Y) := hdot
  -- Assemble the head, middle, and tail blocks.
  calc
    dotProduct (signed_singular_value_profile X) (signed_singular_value_profile Y)
      = ∑ j ∈ Finset.range (m + n), f j := by
          calc
            dotProduct (signed_singular_value_profile X) (signed_singular_value_profile Y)
              = ∑ i : Fin (m + n), f i := by
                  simp [dotProduct, f]
            _ = ∑ j ∈ Finset.range (m + n), f j := by
                  exact Fin.sum_univ_eq_sum_range f (m + n)
    _ = (∑ j ∈ Finset.range p, f j) +
          (∑ j ∈ Finset.Ico p (m + n - p), f j) +
          (∑ j ∈ Finset.Ico (m + n - p) (m + n), f j) := by
            calc
              ∑ j ∈ Finset.range (m + n), f j
                = (∑ j ∈ Finset.range p, f j) + ∑ j ∈ Finset.Ico p (m + n), f j := by
                    symm
                    exact Finset.sum_range_add_sum_Ico f (by omega)
              _ = (∑ j ∈ Finset.range p, f j) +
                    ((∑ j ∈ Finset.Ico p (m + n - p), f j) +
                      ∑ j ∈ Finset.Ico (m + n - p) (m + n), f j) := by
                    rw [← Finset.sum_Ico_consecutive f hp_tail hp_top]
              _ = (∑ j ∈ Finset.range p, f j) +
                    (∑ j ∈ Finset.Ico p (m + n - p), f j) +
                    (∑ j ∈ Finset.Ico (m + n - p) (m + n), f j) := by
                    ring
    _ = dotProduct (singular_value_function X) (singular_value_function Y) +
          0 +
          dotProduct (singular_value_function X) (singular_value_function Y) := by
            rw [hhead, hmiddle, htail]
    _ = 2 * dotProduct (singular_value_function X) (singular_value_function Y) := by
          ring

/-- The dot product of the ordered spectra of two symmetric dilations is twice the dot
product of the ordered singular-value vectors of the original rectangular matrices. -/
lemma dotProduct_symmetric_eigenvalue_function_symmetric_dilation
    (X Y : Matrix (Fin m) (Fin n) ℝ) :
    dotProduct
        (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X))
        (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix Y)) =
      2 * dotProduct (singular_value_function X) (singular_value_function Y) := by
  -- Identify both ordered spectra with their signed singular-value profiles.
  rw [symmetric_dilation_spectrum_eq_signed_singular_value_profile X,
    symmetric_dilation_spectrum_eq_signed_singular_value_profile Y]
  exact dotProduct_signed_singular_profile_eq_two_dotProduct_singular_values X Y

/-- When two symmetric dilations commute, the rectangular cross-Gram
matrices `Xᵀ Y` and `X Yᵀ` are symmetric. -/
lemma symmetric_dilation_commute_implies_cross_gram_isSymm
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (hcomm :
      symmetric_dilation X * symmetric_dilation Y =
        symmetric_dilation Y * symmetric_dilation X) :
    (Xᵀ * Y).IsSymm ∧ (X * Yᵀ).IsSymm := by
  have hblock :
      block_symmetric_dilation X * block_symmetric_dilation Y =
        block_symmetric_dilation Y * block_symmetric_dilation X := by
    -- Undo the shared `finSumFinEquiv` reindexing so the block equations can be read entrywise.
    simpa [symmetric_dilation] using
      congrArg (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm) hcomm
  rw [block_symmetric_dilation_mul, block_symmetric_dilation_mul] at hblock
  constructor
  · have h₂₂ : Xᵀ * Y = Yᵀ * X := by
      -- The `(2,2)` block records the rectangular product `Xᵀ Y`.
      simpa using congrArg Matrix.toBlocks₂₂ hblock
    -- Symmetry follows because the transpose of `Xᵀ Y` is `Yᵀ X`.
    rw [Matrix.IsSymm]
    simpa [Matrix.transpose_mul] using h₂₂.symm
  · have h₁₁ : X * Yᵀ = Y * Xᵀ := by
      -- The `(1,1)` block records the rectangular product `X Yᵀ`.
      simpa using congrArg Matrix.toBlocks₁₁ hblock
    -- The transpose of `X Yᵀ` is `Y Xᵀ`, so the block equality is exactly symmetry.
    rw [Matrix.IsSymm]
    simpa [Matrix.transpose_mul] using h₁₁.symm

/-- Applying the block symmetric dilation to a vector on
`Fin m ⊕ Fin n` simply swaps the two blocks through `X` and `Xᵀ`. -/
lemma block_symmetric_dilation_mulVec_split
    (X : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    block_symmetric_dilation X *ᵥ Sum.elim u v =
      Sum.elim (X.mulVec v) (Xᵀ.mulVec u) := by
  -- Evaluate the block dilation row-by-row and read off the two off-diagonal actions.
  ext a
  cases a with
  | inl i =>
      simp [block_symmetric_dilation, Matrix.mulVec, Matrix.fromBlocks, dotProduct]
  | inr j =>
      simp [block_symmetric_dilation, Matrix.mulVec, Matrix.fromBlocks, dotProduct]
