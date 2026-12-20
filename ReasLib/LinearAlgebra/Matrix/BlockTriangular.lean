/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Sum.Order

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

section Determinant

variable {R ι κ σ : Type*} [CommRing R]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

/-- A splitting of the indices and three blocks determine the determinant.
The entries in the lower left block are arbitrary. -/
theorem det_of_block_triangular (A : Matrix σ σ R) (e : ι ⊕ κ ≃ σ)
    (B : Matrix ι ι R) (D : Matrix κ κ R)
    (h₁₁ : ∀ i j, A (e (.inl i)) (e (.inl j)) = B i j)
    (h₁₂ : ∀ i j, A (e (.inl i)) (e (.inr j)) = 0)
    (h₂₂ : ∀ i j, A (e (.inr i)) (e (.inr j)) = D i j) :
    A.det = B.det * D.det := by
  have h : reindex e.symm e.symm A =
      fromBlocks B 0 (A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)) D := by
    ext (i | i) (j | j)
    · exact h₁₁ i j
    · exact h₁₂ i j
    · rfl
    · exact h₂₂ i j
  rw [← det_reindex_self e.symm A, h, det_fromBlocks_zero₁₂]

/-- Split off a distinguished row whose only possible nonzero entry is diagonal. -/
theorem det_option_of_none (A : Matrix (Option ι) (Option ι) R)
    (h : ∀ i, A none (some i) = 0) :
    A.det = A none none * (A.submatrix some some).det := by
  let e : PUnit.{1} ⊕ ι ≃ Option ι :=
    (Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit ι).symm
  let B : Matrix PUnit.{1} PUnit.{1} R := of fun _ _ => A none none
  rw [det_of_block_triangular A e B (A.submatrix some some) (by intros; rfl)
    (fun _ i => h i) (by intros; rfl), det_unique B]
  rfl

end Determinant

end Matrix
