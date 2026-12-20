/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix null-space correction

`Matrix.nullSpaceCorrection` sends a seed matrix `V` to `(I - U Aᵀ) V` and fixes every
seed whose columns lie in the kernel of `Aᵀ`. For the block row `Aᵀ = [B  N]` and
the block column `U = [B⁻¹; 0]`, correcting the seed `[0; I]` gives `[-B⁻¹ N; I]`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 9.3.
-/

public section

open scoped Matrix

namespace Matrix

section Ring

variable {ι κ σ R : Type*} [Ring R] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The null-space correction sends a seed matrix `V` to `(I - U Aᵀ) V`. -/
@[expose] def nullSpaceCorrection (U A : Matrix ι κ R) (V : Matrix ι σ R) :
    Matrix ι σ R :=
  (1 - U * A.transpose) * V

/-- The null-space correction is left multiplication of the seed by `I - U Aᵀ`. -/
theorem nullSpaceCorrection_eq (U A : Matrix ι κ R) (V : Matrix ι σ R) :
    nullSpaceCorrection U A V = (1 - U * A.transpose) * V := rfl

end Ring

/-- For `Aᵀ = [B  N]` and `U = [[B⁻¹], [0]]`, the null-space correction of the seed
`[[0], [I]]` is `[[-B⁻¹ N], [I]]`, using the total matrix inverse of `B`. -/
theorem nullSpaceCorrection_blockSeed {ι κ R : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix ι ι R) (N : Matrix ι κ R) :
    nullSpaceCorrection
        (fromRows B⁻¹ (0 : Matrix κ ι R))
        (fromCols B N)ᵀ
        (fromRows (0 : Matrix ι κ R) (1 : Matrix κ κ R)) =
      fromRows (-(B⁻¹ * N)) (1 : Matrix κ κ R) := by
  rw [nullSpaceCorrection_eq, transpose_transpose]
  have hProduct :
      fromRows B⁻¹ (0 : Matrix κ ι R) * fromCols B N =
        fromBlocks (B⁻¹ * B) (B⁻¹ * N) 0 0 := by
    rw [fromRows_mul_fromCols]
    simp
  have hCorrection :
      (1 : Matrix (Sum ι κ) (Sum ι κ) R) -
          fromRows B⁻¹ (0 : Matrix κ ι R) * fromCols B N =
        fromBlocks (1 - B⁻¹ * B) (-(B⁻¹ * N)) 0 (1 : Matrix κ κ R) := by
    rw [sub_eq_add_neg, hProduct, ← fromBlocks_one, fromBlocks_neg, fromBlocks_add]
    simp [sub_eq_add_neg]
  -- The zero upper block of the seed eliminates the factor `1 - B⁻¹ * B`.
  rw [hCorrection, fromBlocks_mul_fromRows]
  simp

/-- The null-space correction fixes any seed `Q` whose columns satisfy `Aᵀ Q = 0`.
This includes the null block of a QR factorization when that block satisfies the equation. -/
theorem nullSpaceCorrection_eq_self_of_transpose_mul_eq_zero
    {ι κ σ R : Type*} [Ring R] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A U : Matrix ι κ R) (Q : Matrix ι σ R) (hQ : A.transpose * Q = 0) :
    nullSpaceCorrection U A Q = Q := by
  rw [nullSpaceCorrection_eq]
  have hCorrectionTerm : (U * A.transpose) * Q = 0 := by
    rw [Matrix.mul_assoc, hQ, Matrix.mul_zero]
  rw [Matrix.sub_mul, hCorrectionTerm, Matrix.one_mul, sub_zero]

end Matrix
