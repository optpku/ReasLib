/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file, MatDecompFormal, Wanli Ma, Zichen Wang
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import ReasLib.Analysis.Matrix.DoublyStochastic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Action

/-!
# Permutation matrices and their orthogonal action

The module defines the sets of permutation matrices and generalized real permutation
matrices. A generalized permutation matrix has exactly one nonzero entry in each row
and column, with value `1` or `-1`. Ordinary real permutation matrices act orthogonally
by permuting vector coordinates. Conjugation by a permutation matrix reindexes the rows
and columns together, with formulas for diagonal matrices and for a permutation expansion
of the entrywise squares of an orthogonal matrix.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 7.
-/

@[expose] public section

universe u v

namespace Matrix

/-- The set of permutation matrices is the range of the permutation-matrix map. -/
def permutationMatrices (ι : Type u) (R : Type v) [DecidableEq ι] [Zero R] [One R] :
    Set (Matrix ι ι R) :=
  Set.range fun σ : Equiv.Perm ι ↦ σ.permMatrix R

/-- The defining formula for the set of permutation matrices is the range of the
permutation-matrix map. -/
@[simp] theorem permutationMatrices_def (ι : Type u) (R : Type v)
    [DecidableEq ι] [Zero R] [One R] :
    permutationMatrices ι R = Set.range (fun σ : Equiv.Perm ι ↦ σ.permMatrix R) := by
  rfl

/-- Every permutation matrix belongs to the set of permutation matrices. -/
@[simp] theorem permMatrix_mem_permutationMatrices {ι : Type u} {R : Type v}
    [DecidableEq ι] [Zero R] [One R] (σ : Equiv.Perm ι) :
    σ.permMatrix R ∈ permutationMatrices ι R := by
  rw [permutationMatrices_def]
  exact Set.mem_range_self σ

/-- The set of permutation matrices is nonempty because it contains the identity
permutation matrix. -/
theorem permutationMatrices_nonempty (ι : Type u) (R : Type v)
    [DecidableEq ι] [Zero R] [One R] : Set.Nonempty (permutationMatrices ι R) := by
  refine ⟨(1 : Equiv.Perm ι).permMatrix R, ?_⟩
  exact permMatrix_mem_permutationMatrices (1 : Equiv.Perm ι)

/-- A square matrix belongs to the set of permutation matrices exactly when it is the
matrix associated with some permutation of its index type. -/
@[simp] theorem mem_permutationMatrices_iff {ι : Type u} {R : Type v}
    [DecidableEq ι] [Zero R] [One R] (A : Matrix ι ι R) :
    A ∈ permutationMatrices ι R ↔ ∃ σ : Equiv.Perm ι, A = σ.permMatrix R := by
  constructor
  · intro hA
    rw [permutationMatrices_def] at hA
    rcases hA with ⟨σ, rfl⟩
    exact ⟨σ, rfl⟩
  · rintro ⟨σ, rfl⟩
    exact permMatrix_mem_permutationMatrices σ

/-- Simultaneously reindexing the rows and columns of the matrix of `σ` along `e`
gives the matrix of the conjugate permutation `e.permCongr σ`. -/
theorem permMatrix_reindex {ι ι' R : Type*} [Zero R] [One R] [DecidableEq ι] [DecidableEq ι']
    (e : ι ≃ ι') (σ : Equiv.Perm ι) :
    (σ.permMatrix R).reindex e e = (e.permCongr σ).permMatrix R := by
  classical
  ext i j
  simp [Matrix.reindex_apply, PEquiv.toMatrix_apply,
    Equiv.permCongr_apply, Equiv.eq_symm_apply]

/-- Reindexing both axes along the same equivalence preserves and reflects membership
in the set of permutation matrices. -/
theorem mem_permutationMatrices_reindex {ι ι' R : Type*} [Zero R] [One R]
    [DecidableEq ι] [DecidableEq ι'] (e : ι ≃ ι') (A : Matrix ι ι R) :
    A ∈ permutationMatrices ι R ↔ A.reindex e e ∈ permutationMatrices ι' R := by
  simp only [mem_permutationMatrices_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨e.permCongr σ, permMatrix_reindex e σ⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨e.symm.permCongr σ, ?_⟩
    calc
      A = (A.reindex e e).reindex e.symm e.symm :=
        ((Matrix.reindex e e).symm_apply_apply A).symm
      _ = (e.symm.permCongr σ).permMatrix R := by rw [hσ, permMatrix_reindex]

/-- Permutation matrices over a nonassociative semiring on a finite index type are closed
under matrix multiplication. The product corresponds to the permutations multiplied in reverse
order. -/
theorem mul_mem_permutationMatrices {ι : Type u} {R : Type v}
    [Fintype ι] [DecidableEq ι] [NonAssocSemiring R] (A B : Matrix ι ι R)
    (hA : A ∈ permutationMatrices ι R) (hB : B ∈ permutationMatrices ι R) :
    A * B ∈ permutationMatrices ι R := by
  rcases (mem_permutationMatrices_iff A).1 hA with ⟨σA, rfl⟩
  rcases (mem_permutationMatrices_iff B).1 hB with ⟨σB, rfl⟩
  exact (mem_permutationMatrices_iff _).2 ⟨σB * σA, (permMatrix_mul ..).symm⟩

end Matrix

namespace Matrix

section

variable {n : ℕ}

/-- A real square matrix is a generalized permutation matrix if every entry is `0`, `1`, or `-1`,
and each row and each column contains exactly one nonzero entry. -/
class IsGeneralizedPermutation (A : Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- Every entry is zero, one, or negative one. -/
  entry_eq_zero_or_one_or_neg_one (i j : Fin n) :
    A i j = 0 ∨ A i j = 1 ∨ A i j = -1
  /-- Each row has a unique nonzero entry. -/
  row_existsUnique_ne_zero (i : Fin n) :
    ∃! j : Fin n, A i j ≠ 0
  /-- Each column has a unique nonzero entry. -/
  col_existsUnique_ne_zero (j : Fin n) :
    ∃! i : Fin n, A i j ≠ 0

-- Proof sketch: for the identity matrix, diagonal entries are `1`, off-diagonal entries are `0`,
-- and each row and column has its unique nonzero entry on the diagonal.
/-- The identity matrix is a generalized permutation matrix. -/
instance IsGeneralizedPermutation.one_instance : IsGeneralizedPermutation (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine
    { entry_eq_zero_or_one_or_neg_one := ?_
      row_existsUnique_ne_zero := ?_
      col_existsUnique_ne_zero := ?_ }
  · intro i j
    -- Identity-matrix entries are `1` on the diagonal and `0` off the diagonal.
    by_cases hij : i = j
    · right
      left
      subst j
      simp
    · left
      simp [hij]
  · intro i
    -- In row `i`, the diagonal position `i` is the unique nonzero entry.
    refine ⟨i, ?_, ?_⟩
    · simp
    · intro j hj
      by_contra hji
      have hij : ¬i = j := by
        simpa [eq_comm] using hji
      exact hj (by simp [hij])
  · intro j
    -- In column `j`, the diagonal position `j` is the unique nonzero entry.
    refine ⟨j, ?_, ?_⟩
    · simp
    · intro i hi
      by_contra hij
      exact hi (by simp [hij])

end

end Matrix

section

variable {n : ℕ}

/-- The set of real square matrices whose entries are zero, one, or negative one,
with exactly one nonzero entry in each row and column. -/
def generalizedPermutationMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | Matrix.IsGeneralizedPermutation A}

-- Proof sketch: unfold `generalizedPermutationMatrices`; the right-hand side is exactly the
-- defining set of matrices satisfying `Matrix.IsGeneralizedPermutation`.
/-- The defining formula for `generalizedPermutationMatrices n` is the set of matrices satisfying
`Matrix.IsGeneralizedPermutation`. -/
@[simp] theorem generalizedPermutationMatrices_def (n : ℕ) :
    generalizedPermutationMatrices n = {A | Matrix.IsGeneralizedPermutation A} := by
  -- This theorem is just the unfolded definition of `generalizedPermutationMatrices`.
  rfl

-- Proof sketch: the identity matrix carries the instance
-- `Matrix.IsGeneralizedPermutation (1 : Matrix (Fin n) (Fin n) ℝ)`, so it belongs to the
-- defining set of generalized permutation matrices.
/-- The identity matrix belongs to `generalizedPermutationMatrices n`. -/
@[simp] theorem one_mem_generalizedPermutationMatrices :
    (1 : Matrix (Fin n) (Fin n) ℝ) ∈ generalizedPermutationMatrices n := by
  -- Unfold membership and use the identity-matrix instance proved above.
  rw [generalizedPermutationMatrices_def]
  change Matrix.IsGeneralizedPermutation (1 : Matrix (Fin n) (Fin n) ℝ)
  infer_instance

-- Proof sketch: `generalizedPermutationMatrices n` is nonempty because it contains the identity
-- matrix.
/-- The set `generalizedPermutationMatrices n` is nonempty because it contains the identity
matrix. -/
theorem generalizedPermutationMatrices_nonempty (n : ℕ) :
    Set.Nonempty (generalizedPermutationMatrices n) := by
  -- The identity matrix is a concrete witness in the set.
  exact ⟨1, one_mem_generalizedPermutationMatrices (n := n)⟩

-- Proof sketch: unfold `generalizedPermutationMatrices`; membership in the defining set is exactly
-- the predicate `Matrix.IsGeneralizedPermutation`.
/-- A real square matrix belongs to the set of generalized permutation matrices exactly when
it satisfies the generalized permutation predicate. -/
@[simp] theorem mem_generalizedPermutationMatrices_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ generalizedPermutationMatrices n ↔ Matrix.IsGeneralizedPermutation A := by
  -- Membership in the set is exactly the defining predicate.
  rw [generalizedPermutationMatrices_def]
  change Matrix.IsGeneralizedPermutation A ↔ Matrix.IsGeneralizedPermutation A
  rfl

end

section

variable {n : ℕ}

/-- Permutation matrices over `ℝ` lie in the orthogonal group. -/
theorem permMatrix_mem_orthogonalGroup (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  -- Orthogonality reduces to the permutation matrix times its transpose being the identity.
  refine
    (Matrix.mem_orthogonalGroup_iff
      (A := (σ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).2 ?_
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]
  simp

/-- The orthogonal transformation of `ℝ^n` induced by a permutation of the coordinates. -/
noncomputable def permutationOrthogonalMatrix (σ : Equiv.Perm (Fin n)) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨σ.permMatrix ℝ, permMatrix_mem_orthogonalGroup σ⟩

/-- The family of coordinate-permutation orthogonal matrices of `ℝ^n`. -/
noncomputable def permutationOrthogonalFamily (n : ℕ) :
    Set (Matrix.orthogonalGroup (Fin n) ℝ) :=
  Set.range permutationOrthogonalMatrix

/-- The underlying matrix of a bundled permutation orthogonal matrix is its permutation matrix. -/
theorem coe_permutationOrthogonalMatrix (σ : Equiv.Perm (Fin n)) :
    (permutationOrthogonalMatrix σ : Matrix (Fin n) (Fin n) ℝ) = σ.permMatrix ℝ := by
  rfl

/-- An orthogonal matrix belongs to the coordinate-permutation family exactly when it is induced
by a coordinate permutation. -/
theorem mem_permutationOrthogonalFamily_iff (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    A ∈ permutationOrthogonalFamily n ↔
      ∃ σ : Equiv.Perm (Fin n), permutationOrthogonalMatrix σ = A := by
  rfl

/-- The orthogonal action of a permutation matrix reindexes the coordinates of a vector. -/
lemma permutationOrthogonalMatrix_smul
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    permutationOrthogonalMatrix σ • x = x ∘ σ := by
  -- The orthogonal-group action is matrix multiplication, and `permMatrix_mulVec` computes it.
  simpa [permutationOrthogonalMatrix] using
    (Matrix.permMatrix_mulVec (R := ℝ) (σ := σ) (v := x))

end

section

open Matrix
open scoped BigOperators Matrix

noncomputable section

@[expose] public section

variable {n : ℕ}

/-- Conjugating a reindexed matrix by the permutation matrix of the
reindexing permutation recovers the original matrix. -/
lemma permMatrix_conj_reindex
    (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) :
    (σ.permMatrix ℝ) * Matrix.reindex σ σ A * ((σ.permMatrix ℝ)ᵀ) = A := by
  have hleft :
      (σ.permMatrix ℝ) * Matrix.reindex σ σ A = (Matrix.reindex σ σ A).submatrix σ id := by
    simpa [Equiv.Perm.permMatrix] using
      (PEquiv.toMatrix_toPEquiv_mul (α := ℝ) (f := σ) (M := Matrix.reindex σ σ A))
  -- Multiply once on the left and once on the right to undo both reindexings.
  rw [show (σ.permMatrix ℝ) * Matrix.reindex σ σ A * ((σ.permMatrix ℝ)ᵀ) =
      ((σ.permMatrix ℝ) * Matrix.reindex σ σ A) * ((σ⁻¹).permMatrix ℝ) by
        simp]
  rw [hleft]
  ext i j
  rw [PEquiv.mul_toMatrix_apply,
    show ((Equiv.toPEquiv (σ⁻¹)).symm j) = some (σ j) by rfl]
  simp [Matrix.reindex_apply]

/-- Conjugating a diagonal matrix by a permutation matrix reindexes the
diagonal entries by that permutation. -/
lemma permMatrix_conj_diagonal
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    (σ.permMatrix ℝ) * diagonal x * ((σ.permMatrix ℝ)ᵀ) = diagonal (x ∘ σ) := by
  have hleft :
      (σ.permMatrix ℝ) * diagonal x = (diagonal x).submatrix σ id := by
    simpa [Equiv.Perm.permMatrix] using
      (PEquiv.toMatrix_toPEquiv_mul (α := ℝ) (f := σ) (M := diagonal x))
  -- The permutation matrix just reindexes the diagonal labels.
  rw [show (σ.permMatrix ℝ) * diagonal x * ((σ.permMatrix ℝ)ᵀ) =
      ((σ.permMatrix ℝ) * diagonal x) * ((σ⁻¹).permMatrix ℝ) by
        simp]
  rw [hleft]
  ext i j
  rw [PEquiv.mul_toMatrix_apply,
    show ((Equiv.toPEquiv (σ⁻¹)).symm j) = some (σ j) by rfl]
  simp [Matrix.diagonal]

end

end

open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {n : ℕ}

/-- Simultaneously reindexing a permutation expansion and an orthostochastic matrix preserves
their equality when the weights are conjugated by the same permutation. -/
lemma source0_ordered_birkhoff_matrix_eq_orthostochastic_conjugate
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (w : Equiv.Perm (Fin n) → ℝ) (σ₀ : Equiv.Perm (Fin n))
    (hwP : ((∑ σ, w σ • σ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = fun i j : Fin n => (Q i j)^2) :
    let wOrd : Equiv.Perm (Fin n) → ℝ := fun π ↦ w (σ₀.symm.permCongr π)
    let QOrd : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ Q (σ₀.symm i) (σ₀.symm j)
    ((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = fun i j => (QOrd i j)^2 := by
  exact ordered_birkhoff_matrix_eq_orthostochastic_conjugate Q w σ₀ hwP

end
