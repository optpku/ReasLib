/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Matrix.LDL
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Invertible

/-!
# Cholesky factorization and linear solves

A positive definite real matrix has a lower triangular Cholesky factor, obtained
by multiplying the lower factor of its LDL decomposition by the diagonal matrix of
square roots of the positive diagonal entries.

Given a factorization `A = L * Lᵀ` with `L` invertible, applying the inverses of
`L` and then `Lᵀ` to the right-hand side solves the system with matrix `A`.
-/

namespace LDL

variable {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}

/-- The lower factor in the LDL decomposition of a positive definite real matrix is
lower triangular. -/
public theorem lower_blockTriangular (hC : C.PosDef) :
    (LDL.lower hC).BlockTriangular OrderDual.toDual := by
  -- Invert the lower triangular inverse factor.
  simpa only [LDL.lower] using
    Matrix.blockTriangular_inv_of_blockTriangular
      (M := LDL.lowerInv hC) (b := OrderDual.toDual) (by
        intro i j hij
        change i < j at hij
        exact LDL.isLowerTriangular_lowerInv hC hij)

/-- The diagonal factor in the LDL decomposition of a positive definite real matrix
is positive definite. -/
public theorem diag_posDef (hC : C.PosDef) : (LDL.diag hC).PosDef := by
  -- Conjugation by the invertible lower factor's inverse preserves positive definiteness.
  simpa only [LDL.diag_eq_lowerInv_conj (hS := hC)] using
    hC.mul_mul_conjTranspose_same (B := LDL.lowerInv hC)
      (Matrix.vecMul_injective_of_invertible (LDL.lowerInv hC))

end LDL

namespace Matrix

/-- For a supplied factorization `A = L * Lᵀ` with `L` invertible, applying the inverse of `L`
to `b` and then the inverse of `Lᵀ` gives a solution of the linear system with matrix `A`
and right-hand side `b`. -/
public theorem mulVec_cholesky_solve
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A L : Matrix ι ι R) (b : ι → R) (hfactor : A = L * Lᵀ) (hL : Invertible L) :
    A *ᵥ ((@Matrix.invertibleTranspose _ _ _ _ _ L hL).invOf *ᵥ (hL.invOf *ᵥ b)) = b := by
  let hLt := @Matrix.invertibleTranspose _ _ _ _ _ L hL
  change A *ᵥ (hLt.invOf *ᵥ (hL.invOf *ᵥ b)) = b
  rw [hfactor, ← mulVec_mulVec (hLt.invOf *ᵥ (hL.invOf *ᵥ b)) L Lᵀ,
    mulVec_mulVec (hL.invOf *ᵥ b) Lᵀ hLt.invOf, hLt.mul_invOf_self, one_mulVec,
    mulVec_mulVec b L hL.invOf, hL.mul_invOf_self, one_mulVec]

variable {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}

/-- The diagonal matrix of square roots of the LDL diagonal entries of a positive definite
real matrix recovers the LDL diagonal factor when multiplied by its transpose. -/
private theorem sqrtLdlDiag_mul_transpose_eq (hC : C.PosDef) :
    let Dsqrt : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.diagonal (fun i ↦ Real.sqrt ((LDL.diag hC) i i))
    Dsqrt * Dsqrt.transpose = LDL.diag hC := by
  let Dsqrt : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.diagonal (fun i ↦ Real.sqrt ((LDL.diag hC) i i))
  have hDiagPos : (LDL.diag hC).PosDef := LDL.diag_posDef hC
  change Dsqrt * Dsqrt.transpose = LDL.diag hC
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    exact Real.mul_self_sqrt (le_of_lt (hDiagPos.diag_pos (i := i)))
  · rw [Matrix.diagonal_apply_ne _ hij, LDL.diag, Matrix.diagonal_apply_ne _ hij]

/-- A positive definite real matrix `C` admits a lower triangular Cholesky factor `A`
with `A * A.transpose = C`. -/
public theorem PosDef.exists_lowerTriangular_mul_transpose (hC : C.PosDef) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, A.BlockTriangular OrderDual.toDual ∧ A * A.transpose = C := by
  let Dsqrt : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.diagonal (fun i ↦ Real.sqrt ((LDL.diag hC) i i))
  refine ⟨LDL.lower hC * Dsqrt, ?_, ?_⟩
  · -- The product of two lower triangular matrices is lower triangular.
    exact (LDL.lower_blockTriangular hC).mul
      (Matrix.blockTriangular_diagonal
        (b := OrderDual.toDual)
        (d := fun i ↦ Real.sqrt ((LDL.diag hC) i i)))
  · -- Multiply the LDL lower factor by the square root of the diagonal factor.
    let L : Matrix (Fin d) (Fin d) ℝ := LDL.lower hC
    calc
      (L * Dsqrt) * (L * Dsqrt).transpose
          = L * (Dsqrt * Dsqrt.transpose) * L.transpose := by
              rw [Matrix.transpose_mul]
              simp only [Matrix.mul_assoc]
      _ = L * LDL.diag hC * L.transpose := by
            rw [sqrtLdlDiag_mul_transpose_eq (C := C) hC]
      _ = C := by
            simpa only [L, Matrix.conjTranspose_eq_transpose_of_trivial] using
              LDL.lower_conj_diag (hS := hC)

end Matrix
