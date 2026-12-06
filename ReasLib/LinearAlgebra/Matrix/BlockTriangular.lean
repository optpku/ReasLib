/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Sum.Order

/-!
# Block triangular matrices

Block triangularity depends only on the strict comparisons induced by the
block labels. A square matrix on a subsingleton index type is block triangular
for any map into a preordered label type.
-/

public section

namespace Matrix

/-- Every square matrix on a subsingleton index type is block triangular for any block map
into a preorder, since all indices have the same block label. -/
theorem BlockTriangular.of_subsingleton {ι α R : Type*} [Subsingleton ι] [Preorder α]
    [Zero R] (M : Matrix ι ι R) (b : ι → α) : M.BlockTriangular b := by
  intro i j hij
  rw [Subsingleton.elim j i] at hij
  exact (lt_irrefl (b i) hij).elim

/-- Block triangularity is invariant under relabeling if the two label maps induce
the same strict comparisons on the indices. -/
theorem blockTriangular_relabel_iff {ι α β R : Type*} [LT α] [LT β] [Zero R]
    (M : Matrix ι ι R) (b : ι → α) (c : ι → β)
    (h : ∀ i j, c j < c i ↔ b j < b i) :
    M.BlockTriangular b ↔ M.BlockTriangular c := by
  constructor
  · intro hM i j hij
    exact hM ((h i j).1 hij)
  · intro hM i j hij
    exact hM ((h i j).2 hij)

/-- On a lexicographic sum, a block matrix with upper triangular diagonal blocks and a
zero lower-left block is upper triangular for any upper-right block. -/
theorem blockTriangular_fromBlocks_sumLex {α β R : Type*} [LT α] [LT β] [Zero R]
    {A : Matrix α α R} (B : Matrix α β R) {D : Matrix β β R}
    (hA : A.BlockTriangular id) (hD : D.BlockTriangular id) :
    (fromBlocks A B 0 D).BlockTriangular (id : (α ⊕ₗ β) → (α ⊕ₗ β)) := by
  intro i j hij
  rcases i with (i | i)
  · rcases j with (j | j)
    · exact hA (Sum.Lex.inl_lt_inl_iff.mp hij)
    · exact (Sum.Lex.not_inr_lt_inl hij).elim
  · rcases j with (j | j)
    · simp
    · exact hD (Sum.Lex.inr_lt_inr_iff.mp hij)

end Matrix
