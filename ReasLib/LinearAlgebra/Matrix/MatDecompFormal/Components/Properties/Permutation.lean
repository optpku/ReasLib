/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
Source: https://github.com/wl-ma/MatDecompFormal
-/
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Swap
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Abstractions.MatrixProperty
import ReasLib.LinearAlgebra.Matrix.Permutation

/-!
# Permutation Matrix Property

This file characterizes permutation matrices by explicit permutation witnesses and proves that
swap matrices and products of permutation matrices have this property. The predicate itself needs
only decidable equality on the index type and zero and one in the coefficient type.
-/

namespace MatDecompFormal.Components.Properties

open Matrix

section IsPermutation

variable {ι R : Type*} [Zero R] [One R] [DecidableEq ι]

/-- `IsPermutation A` means that `A` is the matrix of a permutation of its index type. -/
def IsPermutation (A : Matrix ι ι R) : Prop :=
  ∃ (σ : Equiv.Perm ι), A = (Equiv.toPEquiv σ).toMatrix

/--
A row/column swap matrix constructed from `Equiv.swap` is a permutation matrix.
-/
lemma isPermutation_swap (i j : ι) : IsPermutation (swap R i j) := by
  exact (Matrix.mem_permutationMatrices_iff (swap R i j)).1
    (Matrix.permMatrix_mem_permutationMatrices (Equiv.swap i j))

end IsPermutation

section Multiplication

variable {ι R : Type*} [Semiring R] [DecidableEq ι]

/-- The product of two permutation matrices over a semiring on a finite index type is a
permutation matrix. -/
@[simp]
lemma isPermutation_mul {A B : Matrix ι ι R} [Fintype ι]
    (hA : IsPermutation A) (hB : IsPermutation B) : IsPermutation (A * B) := by
  exact (Matrix.mem_permutationMatrices_iff (A * B)).1
    (Matrix.mul_mem_permutationMatrices A B
      ((Matrix.mem_permutationMatrices_iff A).2 hA)
      ((Matrix.mem_permutationMatrices_iff B).2 hB))

end Multiplication

end MatDecompFormal.Components.Properties
