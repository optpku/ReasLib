/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import ReasLib.LinearAlgebra.Matrix.SingularValueDecomposition

/-!
# Singular Value Decomposition Specs

If `A = U * S * Vᴴ` is a singular value decomposition, the right Gram
matrix `Aᴴ * A` is unitarily conjugate to the right Gram matrix `Sᴴ * S` of the
rectangular nonnegative diagonal factor. This identifies their characteristic
polynomials and models the spectrum using the squared singular values.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix

variable {m n : Type u}

/--
Right-Gram spec carried by an SVD witness.

The matrix `S` is the rectangular nonnegative diagonal factor, and the final
equality states that `Aᴴ * A` is the unitary conjugate of the right Gram
matrix `Sᴴ * S` by the right singular factor `V`.
-/
def SVDRightGramSpec
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : Prop :=
  ∃ V : Matrix n n ℂ, ∃ S : Matrix m n ℂ,
    IsUnitaryMatrix V ∧
    IsRectangularDiagonalNonnegative S ∧
    Aᴴ * A = V * (Sᴴ * S) * Vᴴ

/--
An SVD witness identifies `Aᴴ * A` up to unitary conjugacy with the right
Gram matrix `Sᴴ * S` of its rectangular nonnegative diagonal factor. The
diagonal of `Sᴴ * S`, which includes the squared singular values, therefore
represents the eigenvalues of `Aᴴ * A`.
-/
theorem hasSVD_rightGramSpec
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℂ} (hA : HasSVD A) :
    SVDRightGramSpec A := by
  rcases hA with ⟨U, V, S, hU, hV, hS, hEq⟩
  refine ⟨V, S, hV, hS, ?_⟩
  calc
    Aᴴ * A = (U * S * Vᴴ)ᴴ * (U * S * Vᴴ) := by
      rw [hEq]
    _ = V * (Sᴴ * (Uᴴ * U) * S) * Vᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp [Matrix.mul_assoc]
    _ = V * (Sᴴ * S) * Vᴴ := by
      simp [hU.1, Matrix.mul_assoc]

/--
The right Gram matrix of a matrix admitting an SVD is unitarily conjugate
to the right Gram matrix of a rectangular nonnegative diagonal factor.
-/
theorem hasSVD_rightGram_eq_unitary_conjugate
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℂ} (hA : HasSVD A) :
    ∃ V : Matrix n n ℂ, ∃ S : Matrix m n ℂ,
      IsUnitaryMatrix V ∧
      IsRectangularDiagonalNonnegative S ∧
      Aᴴ * A = V * (Sᴴ * S) * Vᴴ :=
  hasSVD_rightGramSpec hA

/--
For a matrix admitting an SVD, its right Gram matrix has the same
characteristic polynomial as the right Gram matrix of a rectangular
nonnegative diagonal factor.
-/
theorem hasSVD_rightGram_charpoly_eq_diagonalGram
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℂ} (hA : HasSVD A) :
    ∃ S : Matrix m n ℂ,
      IsRectangularDiagonalNonnegative S ∧
      (Aᴴ * A).charpoly = (Sᴴ * S).charpoly := by
  rcases hasSVD_rightGramSpec hA with ⟨V, S, hV, hS, hGram⟩
  refine ⟨S, hS, ?_⟩
  let Vunit : (Matrix n n ℂ)ˣ :=
    { val := V
      inv := Vᴴ
      val_inv := hV.2
      inv_val := hV.1 }
  have hconj : Vunit.val * (Sᴴ * S) * Vunit⁻¹.val = Aᴴ * A := by
    simpa [Vunit] using hGram.symm
  calc
    (Aᴴ * A).charpoly = (Vunit.val * (Sᴴ * S) * Vunit⁻¹.val).charpoly := by
      rw [hconj]
    _ = (Sᴴ * S).charpoly := by
      have h := Matrix.charpoly_units_conj Vunit (Sᴴ * S)
      simpa using h

end MatDecompFormal.Instances
