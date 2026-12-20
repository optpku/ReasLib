/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Properties.Permutation
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Properties.Triangular
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.Diagonal
import ReasLib.LinearAlgebra.Matrix.BlockTriangular
import ReasLib.LinearAlgebra.Matrix.Permutation
import ReasLib.LinearAlgebra.Matrix.UnitLowerTriangular

/-!
# Reindex and Matrix Properties

This file collects preservation lemmas for `Matrix.reindex`, including:

* permutation matrices (`IsPermutation`)
* upper triangular / lower triangular / unit lower triangular matrices
  (`IsUpperTriangular`, `IsLowerTriangular`, `IsUnitLowerTriangular`)

After simultaneous reindexing by `e`, the diagonal is the original diagonal composed
with `e.symm`, by `Matrix.diag_submatrix`.
-/

namespace MatDecompFormal.Components.Properties

open Matrix

section EquivBased

variable {ι ι' R : Type*} [Zero R] [One R] [DecidableEq ι] [DecidableEq ι']

/--
Reindexing the permutation matrix `(Equiv.toPEquiv σ).toMatrix` by `e e`
gives the matrix of the conjugate permutation `e.permCongr σ`.
-/
lemma toMatrix_reindex_permCongr (e : ι ≃ ι') (σ : Equiv.Perm ι) :
    ((Equiv.toPEquiv σ).toMatrix : Matrix ι ι R).reindex e e =
      (Equiv.toPEquiv (e.permCongr σ)).toMatrix :=
  Matrix.permMatrix_reindex e σ

/--
`IsPermutation` is preserved under `reindex e e`.
-/
lemma isPermutation_reindex (e : ι ≃ ι') (A : Matrix ι ι R) :
    IsPermutation A ↔ IsPermutation (A.reindex e e) := by
  exact (Matrix.mem_permutationMatrices_iff A).symm.trans
    ((Matrix.mem_permutationMatrices_reindex e A).trans
      (Matrix.mem_permutationMatrices_iff (A.reindex e e)))

end EquivBased

/-- The diagonal after reindexing is the original diagonal composed with `e.symm`. -/
lemma diag_reindex {ι ι' R : Type*} (e : ι ≃ ι') (A : Matrix ι ι R) :
    (A.reindex e e).diag = A.diag ∘ e.symm :=
  Matrix.diag_submatrix A e.symm

/-!
## Triangularity and reindexing along a strictly monotone equivalence
-/

section OrderPropertyBased

-- For order-dependent properties, separate the Equiv from the order-preservation assumption
variable {ι ι' R : Type*} [LinearOrder ι] [Preorder ι'] [Zero R]

/--
Upper triangularity is preserved under the basis change induced by a strictly monotone `Equiv`.
-/
lemma isUpperTriangular_reindex (e : ι ≃ ι') (h_mono : StrictMono e) (A : Matrix ι ι R) :
    IsUpperTriangular A ↔ IsUpperTriangular (A.reindex e e) := by
  change A.BlockTriangular id ↔ (A.reindex e e).BlockTriangular id
  rw [Matrix.blockTriangular_reindex_iff]
  exact Matrix.blockTriangular_relabel_iff A id (id ∘ e) fun _ _ => h_mono.lt_iff_lt

/--
Lower triangularity is preserved under the basis change induced by a strictly monotone `Equiv`.
-/
lemma isLowerTriangular_reindex (e : ι ≃ ι') (h_mono : StrictMono e) (A : Matrix ι ι R) :
    IsLowerTriangular A ↔ IsLowerTriangular (A.reindex e e) := by
  dsimp [IsLowerTriangular]
  have h := isUpperTriangular_reindex (e := e) (h_mono := h_mono) (A := Aᵀ)
  simpa [IsLowerTriangular, Matrix.transpose_reindex] using h

/--
Unit lower triangularity is preserved under the basis change induced by a strictly monotone `Equiv`.
-/
lemma isUnitLowerTriangular_reindex (e : ι ≃ ι') (h_mono : StrictMono e)
    (A : Matrix ι ι R) [One R] :
    Properties.IsUnitLowerTriangular A ↔ Properties.IsUnitLowerTriangular (A.reindex e e) := by
  change (Aᵀ.BlockTriangular id ∧ A.diag = 1) ↔
    ((A.reindex e e)ᵀ.BlockTriangular id ∧ (A.reindex e e).diag = 1)
  simpa only [Matrix.isUnitLowerTriangular_iff_transpose] using
    Matrix.isUnitLowerTriangular_reindex e h_mono A

end OrderPropertyBased

end MatDecompFormal.Components.Properties
