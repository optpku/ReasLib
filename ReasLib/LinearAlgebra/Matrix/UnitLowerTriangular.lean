/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang, MatDecompFormal
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.Diagonal
import ReasLib.LinearAlgebra.Matrix.BlockTriangular

/-!
# Unit lower triangular matrices

A unit lower triangular matrix has zeros above the diagonal and ones on the
diagonal. The lower triangular condition is expressed by block triangularity
for the dual order on the indices. With a finite linearly ordered index type
and coefficients in a commutative ring, the determinant of such a matrix is one.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 1.
-/

@[expose] public section

namespace Matrix

variable {n R : Type*} [LT n] [Zero R] [One R]

/-- A square matrix is unit lower triangular if its entries `M i j` vanish whenever `i < j`
and every diagonal entry is `1`. -/
def IsUnitLowerTriangular (M : Matrix n n R) : Prop :=
  M.BlockTriangular OrderDual.toDual ∧ M.diag = 1

/-- A unit lower triangular matrix is block triangular for the order-dual index map. -/
theorem IsUnitLowerTriangular.blockTriangular_toDual {M : Matrix n n R}
    (hM : M.IsUnitLowerTriangular) :
    M.BlockTriangular OrderDual.toDual :=
  hM.1

/-- The diagonal of a unit lower triangular matrix is the constant function with value `1`. -/
theorem IsUnitLowerTriangular.diag_eq_one {M : Matrix n n R}
    (hM : M.IsUnitLowerTriangular) :
    M.diag = 1 :=
  hM.2

/-- An entry of a unit lower triangular matrix vanishes when its row index is strictly less
than its column index. -/
theorem IsUnitLowerTriangular.apply_eq_zero {M : Matrix n n R}
    (hM : M.IsUnitLowerTriangular) {i j : n} (hij : i < j) :
    M i j = 0 :=
  hM.blockTriangular_toDual <| by
    simpa using (OrderDual.toDual_lt_toDual.mpr hij)

/-- Every diagonal entry of a unit lower triangular matrix is `1`. -/
theorem IsUnitLowerTriangular.apply_diag {M : Matrix n n R}
    (hM : M.IsUnitLowerTriangular) (i : n) :
    M i i = 1 := by
  simpa using congrFun hM.diag_eq_one i

/-- A square matrix is unit lower triangular if and only if its transpose is upper triangular
and its diagonal is the constant function with value `1`. -/
theorem isUnitLowerTriangular_iff_transpose (M : Matrix n n R) :
    M.IsUnitLowerTriangular ↔ Mᵀ.BlockTriangular id ∧ M.diag = 1 :=
  and_congr (Matrix.blockTriangular_transpose_iff (α := nᵒᵈ) (M := M) (b := id)).symm Iff.rfl

/-- Simultaneously reindexing rows and columns along a strictly monotone equivalence
preserves and reflects unit lower triangularity. -/
theorem isUnitLowerTriangular_reindex {ι ι' : Type*} [LinearOrder ι] [Preorder ι']
    (e : ι ≃ ι') (h_mono : StrictMono e) (A : Matrix ι ι R) :
    A.IsUnitLowerTriangular ↔ (A.reindex e e).IsUnitLowerTriangular := by
  unfold IsUnitLowerTriangular
  refine and_congr ?_ ?_
  · rw [Matrix.blockTriangular_reindex_iff]
    refine Matrix.blockTriangular_relabel_iff A OrderDual.toDual (OrderDual.toDual ∘ e) ?_
    intro i j
    change e i < e j ↔ i < j
    exact h_mono.lt_iff_lt
  · -- Reindexing pulls back the diagonal along the inverse equivalence.
    rw [show (A.reindex e e).diag = A.diag ∘ e.symm from Matrix.diag_submatrix A e.symm]
    constructor
    · intro h
      funext i
      exact congrFun h (e.symm i)
    · intro h
      funext i
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, Pi.one_apply] using congrFun h (e i)

/-- The identity matrix is unit lower triangular. -/
theorem isUnitLowerTriangular_one {ι : Type*} [Preorder ι] [DecidableEq ι] :
    IsUnitLowerTriangular (1 : Matrix ι ι R) :=
  ⟨blockTriangular_one (b := OrderDual.toDual), diag_one⟩

/-- On a lexicographic sum, a block matrix with unit lower triangular diagonal blocks and
a zero upper-right block is unit lower triangular for any lower-left block. -/
theorem IsUnitLowerTriangular.fromBlocks_sumLex {α β : Type*} [LT α] [LT β]
    {A : Matrix α α R} (C : Matrix β α R) {D : Matrix β β R}
    (hA : A.IsUnitLowerTriangular) (hD : D.IsUnitLowerTriangular) :
    IsUnitLowerTriangular (n := α ⊕ₗ β) (fromBlocks A 0 C D) := by
  constructor
  · intro i j hij
    rcases i with (i | i) <;> rcases j with (j | j)
    · exact hA.apply_eq_zero (Sum.Lex.inl_lt_inl_iff.mp hij)
    · rfl
    · exact (Sum.Lex.not_inr_lt_inl hij).elim
    · exact hD.apply_eq_zero (Sum.Lex.inr_lt_inr_iff.mp hij)
  · funext i
    rcases i with (i | i)
    · exact hA.apply_diag i
    · exact hD.apply_diag i

/-- A unit lower triangular matrix over a commutative ring has determinant `1`. -/
theorem IsUnitLowerTriangular.det_eq_one {ι S : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing S] {M : Matrix ι ι S} (hM : M.IsUnitLowerTriangular) : M.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular M hM.blockTriangular_toDual]
  simp [hM.apply_diag]

end Matrix
