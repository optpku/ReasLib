/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Norms on real matrices

This module states the axioms of a matrix norm and provides separate predicates
for consistency with vector norms, submultiplicativity, and invariance under
left multiplication by an orthogonal matrix. It includes the reverse triangle
inequality for the norm of a difference and instances showing that the Frobenius
norm is a matrix norm and is submultiplicative on square matrices.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 1.
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix

/-- A map `matrixNorm : Matrix m n ℝ → ℝ` is a matrix norm if it
is nonnegative, vanishes exactly at `0`, is absolutely homogeneous, and satisfies the triangle
inequality. -/
class IsMatrixNorm {m n : Type} [Fintype m] [Fintype n]
    (matrixNorm : Matrix m n ℝ → ℝ) : Prop where
  nonneg : ∀ A, 0 ≤ matrixNorm A
  eq_zero_iff : ∀ A, matrixNorm A = 0 ↔ A = 0
  smul : ∀ (α : ℝ) (A : Matrix m n ℝ), matrixNorm (α • A) = |α| * matrixNorm A
  add_le : ∀ A B : Matrix m n ℝ, matrixNorm (A + B) ≤ matrixNorm A + matrixNorm B

/-- A real matrix function is a norm exactly when it is nonnegative, detects zero,
is absolutely homogeneous, and satisfies the triangle inequality. -/
theorem isMatrixNorm_iff {m n : Type} [Fintype m] [Fintype n]
    (matrixNorm : Matrix m n ℝ → ℝ) :
    IsMatrixNorm matrixNorm ↔
      (∀ A, 0 ≤ matrixNorm A) ∧
        (∀ A, matrixNorm A = 0 ↔ A = 0) ∧
        (∀ (α : ℝ) (A : Matrix m n ℝ), matrixNorm (α • A) = |α| * matrixNorm A) ∧
        ∀ A B : Matrix m n ℝ, matrixNorm (A + B) ≤ matrixNorm A + matrixNorm B := by
  -- This theorem only repackages the four structure fields.
  constructor
  · intro hNorm
    exact ⟨hNorm.nonneg, hNorm.eq_zero_iff, hNorm.smul, hNorm.add_le⟩
  · rintro ⟨hNonneg, hZero, hSmul, hAdd⟩
    exact ⟨hNonneg, hZero, hSmul, hAdd⟩

/-- A pair of vector norms and a matrix norm are consistent
when
matrix-vector multiplication is bounded by their product. -/
class MatrixNormConsistent {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    (matrixNorm : Matrix (Fin m) (Fin n) ℝ → ℝ) : Prop where
  mulVec_le : ∀ A x, codomainNorm (A *ᵥ x) ≤ matrixNorm A * domainNorm x

/-- Expands the consistency condition for vector norms and a matrix norm. -/
theorem matrixNormConsistent_iff {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    (matrixNorm : Matrix (Fin m) (Fin n) ℝ → ℝ) :
    MatrixNormConsistent domainNorm codomainNorm matrixNorm ↔
      ∀ A x, codomainNorm (A *ᵥ x) ≤ matrixNorm A * domainNorm x := by
  constructor
  · intro hCons
    exact hCons.mulVec_le
  · intro hCons
    exact ⟨hCons⟩

/-- A square matrix norm is submultiplicative when it
satisfies
`‖A B‖ ≤ ‖A‖ ‖B‖`. -/
class MatrixNormSubmultiplicative {n : Type} [Fintype n]
    (matrixNorm : Matrix n n ℝ → ℝ) : Prop where
  mul_le : ∀ A B : Matrix n n ℝ, matrixNorm (A * B) ≤ matrixNorm A * matrixNorm B

/-- Expands submultiplicativity for a square matrix norm. -/
theorem matrixNormSubmultiplicative_iff {n : Type} [Fintype n]
    (matrixNorm : Matrix n n ℝ → ℝ) :
    MatrixNormSubmultiplicative matrixNorm ↔
      ∀ A B : Matrix n n ℝ, matrixNorm (A * B) ≤ matrixNorm A * matrixNorm B := by
  constructor
  · intro hSub
    exact hSub.mul_le
  · intro hSub
    exact ⟨hSub⟩

namespace Matrix

/-- Reversing the order of a difference of square real matrices preserves its upper bound
under a matrix norm `N`. -/
theorem matrixNorm_sub_rev_le {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hNorm : IsMatrixNorm N) {A B : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    (hAB : N (A - B) ≤ β) : N (B - A) ≤ β := by
  have hNeg : N (-(A - B)) = N (A - B) := by
    simpa using hNorm.smul (-1) (A - B)
  rw [neg_sub] at hNeg
  rwa [hNeg]

/-- A matrix norm is left orthogonally invariant when left
multiplication by a real orthogonal matrix preserves its value. -/
def IsLeftOrthogonallyInvariantMatrixNorm {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    (matrixNorm : Matrix m n ℝ → ℝ) : Prop :=
  ∀ (U : Matrix m m ℝ), U ∈ Matrix.orthogonalGroup m ℝ →
    ∀ A : Matrix m n ℝ, matrixNorm (U * A) = matrixNorm A

/-- Expands left orthogonal invariance for a matrix norm. -/
theorem isLeftOrthogonallyInvariantMatrixNorm_iff {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] (matrixNorm : Matrix m n ℝ → ℝ) :
    IsLeftOrthogonallyInvariantMatrixNorm matrixNorm ↔
      ∀ (U : Matrix m m ℝ), U ∈ Matrix.orthogonalGroup m ℝ →
        ∀ A : Matrix m n ℝ, matrixNorm (U * A) = matrixNorm A := by
  -- The definition is already in iff form.
  rfl

end Matrix

section

open scoped Matrix.Norms.Frobenius

/-- The Frobenius norm on `Matrix m n ℝ` is a matrix norm. -/
instance instIsMatrixNormFrobenius {m n : Type} [Fintype m] [Fintype n] :
    IsMatrixNorm (fun A : Matrix m n ℝ ↦ ‖A‖) := by
  -- The Frobenius norm inherits the matrix-norm axioms from the ambient normed group structure.
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A
    exact norm_nonneg A
  · intro A
    exact norm_eq_zero
  · intro α A
    simpa [Real.norm_eq_abs] using norm_smul α A
  · intro A B
    exact norm_add_le A B

namespace Matrix

/-- The Frobenius norm is a submultiplicative matrix norm on square matrices. -/
instance frobeniusMatrixNorm_isSubmultiplicative {n : Type} [Fintype n] :
    MatrixNormSubmultiplicative (fun A : Matrix n n ℝ ↦ ‖A‖) := by
  exact ⟨Matrix.frobenius_norm_mul⟩

end Matrix

end
