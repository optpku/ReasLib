/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Rational column Hermite normal form

A rational matrix in column Hermite normal form consists of a square lower
triangular block followed by zero columns. The diagonal is positive, and each
entry below the diagonal is nonnegative and strictly smaller than the diagonal
entry in its row. The module gives an equivalent block presentation and proves
that positive scalar multiplication preserves the form.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section ColumnHermite

variable {m n : ℕ}

/-- A rational matrix `A : Matrix (Fin m) (Fin n) ℚ` is in column Hermite normal form when, after
identifying `n` with `m + r`, its columns split as `D` followed by a zero block, where `D` is
lower triangular, has positive diagonal entries, and every strict subdiagonal entry is
nonnegative and strictly smaller than the diagonal entry in its row. -/
def IsColumnHermiteNormalForm (A : Matrix (Fin m) (Fin n) ℚ) : Prop :=
  ∃ r : ℕ, ∃ h : n = m + r,
    let Aprime : Matrix (Fin m) (Fin m ⊕ Fin r) ℚ :=
      Matrix.reindex (Equiv.refl _) ((finCongr h).trans finSumFinEquiv.symm) A
    let D : Matrix (Fin m) (Fin m) ℚ := Matrix.toCols₁ Aprime
    let Z : Matrix (Fin m) (Fin r) ℚ := Matrix.toCols₂ Aprime
    Z = 0 ∧
      D.BlockTriangular OrderDual.toDual ∧
      (∀ i, 0 < D i i) ∧
      (∀ i j, j < i → 0 ≤ D i j ∧ D i j < D i i)

/-- The column Hermite predicate is equivalent to an explicit `fromCols` block presentation with a zero trailing block and the required properties on the leading block. -/
theorem isColumnHermiteNormalForm_iff_exists_block
    (A : Matrix (Fin m) (Fin n) ℚ) :
    A.IsColumnHermiteNormalForm ↔
      ∃ r : ℕ, ∃ h : n = m + r, ∃ D : Matrix (Fin m) (Fin m) ℚ,
        Matrix.reindex (Equiv.refl _) ((finCongr h).trans finSumFinEquiv.symm) A =
          Matrix.fromCols D 0 ∧
        D.BlockTriangular OrderDual.toDual ∧
        (∀ i, 0 < D i i) ∧
        (∀ i j, j < i → 0 ≤ D i j ∧ D i j < D i i) := by
  constructor
  · -- Extract the canonical leading block and reconstruct the matrix from its two projections.
    intro hA
    unfold IsColumnHermiteNormalForm at hA
    rcases hA with ⟨r, h, hzero, htriangular, hpositive, hreduced⟩
    let A' : Matrix (Fin m) (Fin m ⊕ Fin r) ℚ :=
      Matrix.reindex (Equiv.refl _) ((finCongr h).trans finSumFinEquiv.symm) A
    have hblock : A' = Matrix.fromCols (Matrix.toCols₁ A') 0 := by
      calc
        A' = Matrix.fromCols (Matrix.toCols₁ A') (Matrix.toCols₂ A') :=
          (Matrix.fromCols_toCols A').symm
        _ = Matrix.fromCols (Matrix.toCols₁ A') 0 := congrArg _ hzero
    exact ⟨r, h, Matrix.toCols₁ A', hblock, htriangular, hpositive, hreduced⟩
  · -- Project the explicit block equality to recover the defining leading and trailing blocks.
    rintro ⟨r, h, D, hblock, htriangular, hpositive, hreduced⟩
    let A' : Matrix (Fin m) (Fin m ⊕ Fin r) ℚ :=
      Matrix.reindex (Equiv.refl _) ((finCongr h).trans finSumFinEquiv.symm) A
    have hleading : Matrix.toCols₁ A' = D := by
      simpa only [Matrix.toCols₁_fromCols] using congrArg Matrix.toCols₁ hblock
    have htrailing : Matrix.toCols₂ A' = 0 := by
      simpa only [Matrix.toCols₂_fromCols] using congrArg Matrix.toCols₂ hblock
    unfold IsColumnHermiteNormalForm
    refine ⟨r, h, htrailing, ?_, ?_, ?_⟩
    · rw [hleading]
      exact htriangular
    · rw [hleading]
      exact hpositive
    · rw [hleading]
      exact hreduced

/-- A matrix in column Hermite normal form has at least as many columns as rows. -/
theorem IsColumnHermiteNormalForm.shape
    {A : Matrix (Fin m) (Fin n) ℚ}
    (hA : A.IsColumnHermiteNormalForm) :
    m ≤ n := by
  -- The shape witness writes the number of columns as the number of rows plus a remainder.
  unfold IsColumnHermiteNormalForm at hA
  rcases hA with ⟨r, h, _⟩
  omega

/-- For a matrix in column Hermite normal form, the trailing block vanishes after the canonical
column reindexing to `Fin m ⊕ Fin r`. -/
theorem IsColumnHermiteNormalForm.trailing_zero
    {A : Matrix (Fin m) (Fin n) ℚ}
    (hA : A.IsColumnHermiteNormalForm) :
    ∃ r : ℕ, ∃ h : n = m + r,
      Matrix.toCols₂
          (Matrix.reindex (Equiv.refl _) ((finCongr h).trans finSumFinEquiv.symm) A) = 0 := by
  -- Reuse the same dimension witnesses and trailing-block equation stored in the definition.
  unfold IsColumnHermiteNormalForm at hA
  rcases hA with ⟨r, h, hzero, _⟩
  exact ⟨r, h, hzero⟩

/-- Positive scalar rescaling preserves column Hermite normal form. -/
theorem IsColumnHermiteNormalForm.smul_pos
    {A : Matrix (Fin m) (Fin n) ℚ} {q : ℚ}
    (hq : 0 < q)
    (hA : A.IsColumnHermiteNormalForm) :
    (q • A).IsColumnHermiteNormalForm := by
  rw [Matrix.isColumnHermiteNormalForm_iff_exists_block] at hA ⊢
  rcases hA with ⟨r, h, D, hblock, htri, hdiag, hsub⟩
  refine ⟨r, h, q • D, ?_, ?_, ?_, ?_⟩
  · -- The same block decomposition works after scaling every entry by `q`.
    change q • (Matrix.reindex (Equiv.refl (Fin m)) ((finCongr h).trans finSumFinEquiv.symm) A) =
      Matrix.fromCols (q • D) 0
    rw [hblock]
    ext i j
    cases j with
    | inl j =>
        simp
    | inr j =>
        simp
  · -- Positive scaling preserves lower triangularity because zero entries stay zero.
    intro i j hij
    simp [htri hij]
  · -- The diagonal stays positive after multiplying by a positive scalar.
    intro i
    exact mul_pos hq (hdiag i)
  · -- The reduced subdiagonal inequalities scale by the same positive factor.
    intro i j hij
    rcases hsub i j hij with ⟨hij_nonneg, hij_lt⟩
    exact ⟨mul_nonneg hq.le hij_nonneg, mul_lt_mul_of_pos_left hij_lt hq⟩

/-- A matrix with no rows is already in column Hermite normal form. -/
lemma isColumnHermiteNormalForm_finZero
    (A : Matrix (Fin 0) (Fin n) ℚ) :
    A.IsColumnHermiteNormalForm := by
  -- Expanding the predicate leaves only empty-index obligations.
  rw [Matrix.isColumnHermiteNormalForm_iff_exists_block]
  refine ⟨n, by simp, 0, ?_, ?_, ?_, ?_⟩
  · -- There are no rows, so the reindexed matrix is forced.
    ext i
    exact Fin.elim0 i
  · -- Lower triangularity is vacuous on the empty index type.
    intro i j hij
    exact Fin.elim0 i
  · -- There is no diagonal to check.
    intro i
    exact Fin.elim0 i
  · -- The reduced subdiagonal condition is also vacuous.
    intro i j hij
    exact Fin.elim0 i

end ColumnHermite

end Matrix
